"""Replay the independent statement and conversion after the lattice build."""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

here = Path(__file__).resolve().parent
sup = here.parent
root = sup.parents[2]
sys.path.insert(0, str(root / "replay"))
from replay import scan_export, STANDARD_AXIOMS, EXPORT_ROOTS, NANODA_STACK_BYTES, sha256_file


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(f):
    return json.loads(f.read_text())


def write(f, data):
    f.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def controls():
    """Rescore the frozen judgments. The reviewer did not see the key."""
    pairs = read(here / "controls.json")["pairs"]
    require(len(pairs) == 28 and len({p["id"] for p in pairs}) == 28, "control set")
    for i in range(14):
        cases = [p for p in pairs if p["slot"] == i]
        require(len(cases) == 2 and sum(p["edit"] == "same" for p in cases) == 1, "slot")
    for p in pairs:
        verdict = "match" if p["edit"] == "same" else "mismatch"
        require(p["review"]["verdict"] == verdict and p["correct"], p["id"])
        text = " ".join((sup / p["path"]).read_text().split())
        fragment = p["lean"]
        if p["edit"] == "lean":
            require(p["after"] in fragment, p["id"])
            fragment = fragment.replace(p["after"], p["before"], 1)
        require(" ".join(fragment.split()) in text, "source " + p["id"])
    counts = {t: sum(p["edit"] == t for p in pairs) for t in ("same", "lean", "math")}
    require(counts == {"same": 14, "math": 7, "lean": 7}, "control counts")
    return counts


def dependencies(build):
    dirs = [build, *build.parents[:4]]
    for i, (sub, file) in enumerate([("lattice", "result.json"), ("bridges", "result.json"),
                                     ("starts", "starts-result.json"), ("extension", "lean-result.json")]):
        require(sha256_file(dirs[i]/file) == sha256_file(sup/sub/file), sub + " receipt")
        record = read(dirs[i]/file)
        for name, digest in record["source_sha256"].items():
            require(sha256_file(sup/sub/name) == digest, name)
            require((dirs[i]/name).with_suffix(".olean").is_file(), name + " build")
            if (dirs[i]/name).exists():
                require(sha256_file(dirs[i]/name) == digest, name + " input")
    for name, digest in record["base_sha256"].items():
        require(sha256_file(sup/name) == digest and (dirs[4]/name).with_suffix(".olean").is_file(), name)
    return dirs


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("lattice", type=Path, help="Directory printed by lattice/replay.py")
parser.add_argument("--kernel", action="store_true", help="Also stream the proofs to Nanoda")
args = parser.parse_args()
counts = controls()
build = args.lattice.resolve(strict=True)
dirs = dependencies(build)
work = Path(tempfile.mkdtemp(prefix="translation-", dir=build))
print(work, flush=True)
elan = Path(os.getenv("ELAN_HOME", Path.home()/".elan"))/"toolchains/leanprover--lean4---v4.33.1"
lean = elan/"bin/lean"
version = subprocess.check_output([lean, "--version"], text=True).strip()
require(version == read(build/"result.json")["lean"], "Lean version")
paths = [work, *dirs, root/".lake/build/lib/lean",
         *sorted((root/".lake/packages").glob("*/.lake/build/lib/lean")), elan/"lib/lean"]
env = dict(os.environ, LEAN_SYSROOT=str(elan), LEAN_PATH=os.pathsep.join(map(str, paths)))
order = ("PaperSpec Scope Bridge First ShortBridge Middle Outer Costs Finish Controls "
         "Scalar Charges Gain Rows Cover Combine RoundTrip Adversarial").split()
require({f.stem for f in here.glob("*.lean")} == set(order), "module set")
module = "TranslationProofs"
sources = {}
names = ["E137Cert.Lattice.all_widths_reduced", "Audit137.supplied"]
for stem in order + [module]:
    f = work/(stem+".lean")
    if stem == module:
        f.write_text("import RoundTrip\nimport Adversarial\n")
    else:
        shutil.copyfile(here/f.name, f)
        sources[f.name] = sha256_file(f)
        text = f.read_text()
        namespace = re.search(r"^namespace (\w+)$", text, re.M)[1]
        names.extend(namespace+"."+s for s in re.findall(r"^theorem (\w+)", text, re.M))
    job = subprocess.run([lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                          "-DwarningAsError=true", "-o", stem+".olean", f.name], cwd=work,
                         env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    (work/(stem+".log")).write_text(job.stdout)
    require(job.returncode == 0 and "sorryAx" not in job.stdout, stem+"\n"+job.stdout[:2200])
    print("Checked", stem, flush=True)
require(len(names) == len(set(names)), "duplicate target")
require({"Audit137.same_goal", "Round137.raw_to_release", "Round137.round_trip",
         "Round137.with_lists", "Tests137.drop_exception"} <= set(names), "missing roots")
record = dict(status="pass", lean=version, source_sha256=sources, controls=counts,
              controls_sha256=sha256_file(here/"controls.json"),
              lattice_sha256=sha256_file(build/"result.json"), roots=sorted(names))
write(work/"result.json", record)
if not args.kernel:
    sys.exit(0)

tools = {}
for key, var, rel in [("exporter", "REPLAY_EXPORTER", "lean4export"),
                      ("kernel", "REPLAY_NANODA", "bin/nanoda_bin")]:
    tools[key] = Path(os.environ.get(var, root/"replay/_tools"/rel)).resolve(strict=True)
tool_hash = {k: sha256_file(v) for k,v in tools.items()}
expected = read(root/"replay/receipts/erdos137-small-widths.json")["tools"]
for key, digest in tool_hash.items():
    require(digest == expected[key]["sha256"], key+" differs from reference")
print('Exporting',len(names),'named theorems',flush=True)
command=[tools['exporter'],module,'--',*names,*EXPORT_ROOTS]
cfg={'export_file_path':None,'use_stdin':True,'permitted_axioms':STANDARD_AXIOMS,
     'unpermitted_axiom_hard_error':True,'unsafe_permit_all_axioms':False,'nat_extension':True,
     'string_extension':True,'num_threads':1,'pp_declars':[],'pp_to_stdout':True,
     'print_axioms':False,'print_success_message':True}
(work/'kernel.json').write_text(json.dumps(cfg))
start=time.monotonic()
check=['sh','-c',f'ulimit -s {NANODA_STACK_BYTES//1024} && exec "$0" "$@"',
       tools['kernel'],'kernel.json']
# Split the same stream to the declaration scanner and the independent
# kernel. No uncompressed or compressed export file goes to disk.
require(shutil.disk_usage(work).free>1600*2**20,'insufficient working space')
with subprocess.Popen(command,env=env,cwd=work,stdout=subprocess.PIPE) as source, \
     subprocess.Popen(check,env=env,cwd=work,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                      text=True) as verifier:
    fd=verifier.stdin.fileno()
    with subprocess.Popen(['tee',f'/dev/fd/{fd}'],pass_fds=(fd,),stdin=source.stdout,
                          stdout=subprocess.PIPE) as splitter:
        source.stdout.close()
        verifier.stdin.close()
        done=threading.Event()
        def guard():
            while not done.wait(2):
                if shutil.disk_usage(work).free<900*2**20 or time.monotonic()-start>900:
                    print('Resource guard stopped the replay',flush=True)
                    for child in (source,splitter,verifier):
                        if child.poll() is None:child.terminate()
                    return
        watcher=threading.Thread(target=guard,daemon=True)
        watcher.start()
        try:
            rec=scan_export(Path('/dev/fd')/str(splitter.stdout.fileno()))
            require(splitter.wait()==0 and source.wait()==0,'export stream incomplete')
            print('Streamed',rec['bytes'],'bytes',flush=True)
            output=verifier.stdout.read()
            require(verifier.wait()==0,'independent kernel failure')
        finally:
            done.set()
declared=rec.pop('declared_names')
require(set(names)<=declared,'missing exported roots')
require(set(rec['axioms'])<=set(STANDARD_AXIOMS),'unexpected axioms')
print(rec['bytes'],'bytes,',rec['declarations'],'declarations, axioms',rec['axioms'],flush=True)
print(output.strip(),flush=True)
m=re.fullmatch(r'Checked (\d+) declarations with no errors\n',output)
require(m is not None,'unexpected kernel response')
require(int(m[1])==rec["declarations"],"kernel and scanner counts differ")
write(work/"kernel-result.json", dict(
    scope="Independent paper-side statement and deduction, comparison with the released conclusion, "
          "rounding implication and negative controls. All thirteen premises remain.",
    status="pass", tool_sha256=tool_hash, export=rec, checked_declarations=int(m[1]),
    named_roots=len(names), replay_sha256=sha256_file(work/"result.json")))
