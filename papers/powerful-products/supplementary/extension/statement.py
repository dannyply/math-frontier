"""Compare the linked conditional statement with an explicit reference and a false control."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
sys.path.insert(0, str(root/'replay'))
from replay import EXPORT_ROOTS, sha256_file

def require(ok, message):
    if not ok:
        raise ValueError(message)

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('build', type=Path)
args = cli.parse_args()
build = args.build.resolve(strict=True)
work = Path(tempfile.mkdtemp(prefix='statement-', dir=build))
print(work, flush=True)
linked = json.loads((here/'linked-result.json').read_text())
receipt = json.loads((build/'lean-result.json').read_text())
for key, base in [('source_sha256',here), ('base_sha256',here.parent)]:
    require(receipt[key] == linked[key], 'different Lean build')
    for f, digest in linked[key].items():
        require(sha256_file(base/f) == digest, f+' changed')
tools = json.loads((root/'replay/receipts/erdos137-small-widths.json').read_text())['tools']
def binary(key, var, default):
    p = Path(os.getenv(var, root/'replay/_tools'/default)).resolve(strict=True)
    require(sha256_file(p)==tools[key]['sha256'], 'unexpected '+key)
    return p
exporter = binary('exporter','REPLAY_EXPORTER','lean4export')
comparator = binary('comparator','REPLAY_COMPARATOR','replay-comparator')
tc = Path(os.getenv('ELAN_HOME',Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
libs = [work,build,build.parent,root/'.lake/build/lib/lean',
        *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')),tc/'lib/lean']
env = dict(os.environ, LEAN_SYSROOT=str(tc), LEAN_PATH=os.pathsep.join(map(str,libs)))
target = 'E137Cert.all_widths'
def run(command, **opts):
    return subprocess.run(command, env=env, cwd=work, timeout=1200, check=True, **opts)

def reference(negative):
    module = 'FalseLength' if negative else 'Challenge'
    src = (here/'claim.lean.in').read_text()
    require(src.count('REFERENCE_ONLY')==1 and src.count('length : 3 ≤ width')==1, 'reference shape')
    if negative:
        src = src.replace('length : 3 ≤ width','length : 2 ≤ width')
    # Only the comparison target has an empty body. Never import this in the candidate.
    (work/(module+'.lean')).write_text(src.replace('REFERENCE_ONLY','by sorry'))
    run([tc/'bin/lean','-j1','-o',module+'.olean',module+'.lean'])
    path = work/(module+'.ndjson')
    with path.open('wb') as out:
        run([exporter,module,'--',target,*EXPORT_ROOTS],stdout=out)
    print(module, path.stat().st_size, flush=True)
    return path

require(shutil.disk_usage(work).free>768*2**20,'insufficient temporary space')
good, bad = reference(False), reference(True)
# Reconstruct the root order of the independently checked stream. Verify all
# bytes before comparison, so no different proof can be substituted.
modules = ('KernelFilter Production Decompose InfiniteTail CubeBands Bands Envelope '
           'Pairs Short Assembly Coverage TableNine Carriers SectionTwo AllWidths').split()
names = []
for module in modules:
    text = (here/(module+'.lean')).read_text()
    ns = re.search(r'^namespace (E137Cert(?:[.]\w+)*)$', text, re.M)[1]
    names.extend(ns+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M))
require(sorted(names)==linked['theorems'] and target in names,'unexpected roots')
candidate = work/'candidate.ndjson.gz'
with subprocess.Popen([exporter,'AllWidths','--',*names,*EXPORT_ROOTS], env=env,
                      cwd=work, stdout=subprocess.PIPE) as source:
    with candidate.open('wb') as out:
        run(['gzip','-1c'],stdin=source.stdout,stdout=out)
    require(source.wait()==0,'failed to export candidate')
with gzip.open(candidate,'rb') as src:
    digest = hashlib.sha256()
    while chunk := src.read(2**20):
        digest.update(chunk)
require(digest.hexdigest()==linked['export']['sha256'],'different candidate export')
print('Candidate matches linked Nanoda export', flush=True)

def compare(path, negative):
    request = dict(referenceExport=str(path),candidateExport='/dev/stdin',
                   theoremName=target,memoryMiB=6144)
    req = path.with_suffix('.json')
    req.write_text(json.dumps(request))
    with subprocess.Popen(['gzip','-dc',candidate],stdout=subprocess.PIPE) as feed:
        p = subprocess.run([comparator,req],stdin=feed.stdout,capture_output=True,
                           text=True,cwd=work,timeout=1200)
        feed.stdout.close()
        require(feed.wait()==0,'incomplete input')
    msg = (p.stdout+p.stderr).strip()
    print(msg[-800:],flush=True)
    if negative:
        require(p.returncode!=0 and re.search(r"do not match|don't match|does not match",msg),
                'expected a statement mismatch')
        return 'mismatch'
    require(p.returncode==0, 'statement check failed')
    diag = json.loads(p.stdout.strip().splitlines()[-1])
    require(diag['theorem_name']==target and diag['statement_comparison'] and diag['axiom_audit'],
            'unexpected response')
    return diag

result = dict(scope='Statement of all_widths only. Shared premise definitions. No verification of the premises.',
              target=target, proof_export_sha256=digest.hexdigest(),
              reference_sha256=sha256_file(here/'claim.lean.in'),
              comparator_sha256=sha256_file(comparator), exporter_sha256=sha256_file(exporter),
              reference_export_sha256=sha256_file(good), control_export_sha256=sha256_file(bad),
              comparison=compare(good,False), changed_minimum_width_to_two=compare(bad,True))
(work/'comparison-result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print('Conditional statement matched. Changed minimum width was rejected.')
