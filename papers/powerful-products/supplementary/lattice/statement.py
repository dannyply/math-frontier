"""Match the three 13-input deductions to Appendix B and its two variants."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
sys.path.insert(0, str(root / 'replay'))
from replay import EXPORT_ROOTS, sha256_file


def require(ok, why):
    if not ok:
        raise ValueError(why)


def replace_once(s, before, after):
    require(s.count(before) == 1, 'unexpected template near ' + before)
    return s.replace(before, after)


def challenges():
    # Only the early and filtered lists and the infinite-range estimate vary.
    reduced = (here / 'claim.lean.in').read_text()
    label = 'Lattice.all_widths_reduced'
    local = replace_once(reduced, label, 'all_widths_from_local')
    local = replace_once(local, 'Lattice.Early', 'Short.First')
    local = replace_once(local, 'Lattice.ReducedFiltered', 'Short.Filtered')
    scan = replace_once(local, 'all_widths_from_local', 'all_widths_after_scan')
    scan = replace_once(scan, 'PrimeCost.Local', 'Bands.TailEstimate')
    return [(label, reduced), ('all_widths_from_local', local), ('all_widths_after_scan', scan)]


def kernel_inputs(build):
    record = json.loads((here / 'kernel-result.json').read_text())
    require(record['status'] == 'pass', 'kernel check missing')
    require(record['replay_sha256'] == sha256_file(build / 'result.json')
            == sha256_file(here / 'result.json'), 'wrong lattice build')
    # Reproduce the module and root order of kernel.py. The candidate stream
    # must match its checked SHA-256, including the proof bodies, byte for byte.
    modules, names = [], []
    for f, digest in sorted(record['source_sha256'].items()):
        if f == '../bridges/ReuseHeight.lean':
            require(sha256_file(here / f) == digest == sha256_file(build.parent / 'ReuseHeight.lean'),
                    'different height proof')
            continue
        require(sha256_file(here / f) == digest == sha256_file(build / f), f+' changed')
        modules.append(Path(f).stem)
        text = (here / f).read_text()
        ns = re.search(r'^namespace (E137Cert(?:[.]\w+)*)$', text, re.M)[1]
        names.extend(ns+'.'+n for n in re.findall(r'^theorem (\w+)', text, re.M))
    modules.extend(['ReuseHeight', 'AllWidths', 'AfterScan', 'AfterAverage'])
    names.extend('E137Cert.Reuse.'+n for n in ('sharpen', 'dyadic', 'fits'))
    names.extend(['E137Cert.all_widths', 'E137Cert.all_widths_after_scan',
                  'E137Cert.all_widths_from_local'])
    require(sorted(names) == record['theorems'], 'kernel roots changed')
    return modules, names, record['export']['sha256']


def main(build):
    build = build.resolve(strict=True)
    modules, names, expected = kernel_inputs(build)
    tools = json.loads((root/'replay/receipts/erdos137-small-widths.json').read_text())['tools']

    def binary(key, var, default):
        path = Path(os.getenv(var, root/'replay/_tools'/default)).resolve(strict=True)
        require(sha256_file(path) == tools[key]['sha256'], 'unexpected '+key)
        return path

    exporter = binary('exporter', 'REPLAY_EXPORTER', 'lean4export')
    comparator = binary('comparator', 'REPLAY_COMPARATOR', 'replay-comparator')
    tc = Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
    work = Path(tempfile.mkdtemp(prefix='statement-', dir=build))
    print(work, flush=True)
    libs = [build, *list(build.parents)[:4], root/'.lake/build/lib/lean',
            *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')), tc/'lib/lean']
    require(shutil.disk_usage(work).free > 1600*2**20, 'insufficient scratch space')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        env = dict(os.environ, LEAN_SYSROOT=str(tc),
                   LEAN_PATH=os.pathsep.join(map(str, [scratch, *libs])))

        def export(module, source, roots, destination):
            (scratch/(module+'.lean')).write_text(source)
            subprocess.run([tc/'bin/lean', '-j1', '-o', module+'.olean', module+'.lean'],
                           env=env, cwd=scratch, timeout=600, check=True)
            with destination.open('wb') as out:
                subprocess.run([exporter, module, '--', *roots, *EXPORT_ROOTS], stdout=out,
                               env=env, cwd=scratch, timeout=600, check=True)
            return sha256_file(destination)

        candidate = scratch/'proof.ndjson'
        digest = export('LatticeProofs', ''.join('import '+m+'\n' for m in modules), names, candidate)
        require(digest == expected, 'different proof from the joint Nanoda replay')
        print('Matched Nanoda proof stream', digest, flush=True)

        def compare(name, source, control):
            require(name in names, 'unknown comparison target')
            # Only the reference uses an empty proof. It cannot be imported by
            # the proof being checked, which has already been exported above.
            text = replace_once(source, 'REFERENCE_ONLY', 'by sorry')
            ref = scratch/'reference.ndjson'
            sha = export('Challenge', text, [name], ref)
            request = scratch/'request.json'
            request.write_text(json.dumps(dict(theoremName=name, referenceExport=str(ref),
                                               candidateExport=str(candidate), memoryMiB=6144)))
            p = subprocess.run([comparator, request], text=True, capture_output=True,
                               cwd=scratch, timeout=1200)
            msg = (p.stdout+p.stderr).strip()
            print(name, control, msg[-620:], flush=True)
            result = dict(source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                          reference_export_sha256=sha)
            if control != 'expected':
                require(p.returncode != 0 and re.search(r"do not match|don't match|does not match", msg),
                        'expected a statement mismatch')
                result['result'] = 'mismatch'
            else:
                require(p.returncode == 0, 'comparison failed')
                diag = json.loads(p.stdout.strip().splitlines()[-1])
                require(diag['theorem_name'] == name and diag['statement_comparison']
                        and diag['axiom_audit'], 'unexpected comparator response')
                result['comparison'] = diag
            return result

        checks = {}
        for short, ref in challenges():
            name = 'E137Cert.'+short
            controls = {'expected': ref,
                        'width_two': replace_once(ref, 'minimum : 3 ≤ k', 'minimum : 2 ≤ k')}
            if short == 'Lattice.all_widths_reduced':
                controls['shorter_pair_search'] = replace_once(
                    ref, 'PairTest start length 31 9000000', 'PairTest start length 30 9000000')
            checks[name] = {key: compare(name, src, key) for key, src in controls.items()}
        require(sha256_file(candidate) == digest, 'candidate changed during comparison')
    result = dict(scope='Three conditional statements with shared predicate definitions. No proof of the premises.',
                  proof_export_sha256=digest, reference_sha256=sha256_file(here/'claim.lean.in'),
                  checker_sha256=sha256_file(Path(__file__)), comparator_sha256=sha256_file(comparator),
                  exporter_sha256=sha256_file(exporter), checks=checks)
    (work/'comparison-result.json').write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print('Matched all three statements. Rejected all four altered statements.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    main(parser.parse_args().build)
