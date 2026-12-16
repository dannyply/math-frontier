"""Rebuild in an empty directory on top of the small-start replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
sup = here.parent
root = here.parents[3]
order = ['PrimeCost', 'ShiftCost', 'Average', 'AfterAverage',
         'ReuseHeight', 'Reuse', 'NormGuard', 'SplitFilter']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay(starts):
    starts = starts.resolve(strict=True)
    ext = starts.parent
    base = ext.parent
    previous = starts/'starts-result.json'
    require(sha(previous) == sha(sup/'starts'/previous.name), 'small-start receipt')
    initial = json.loads(previous.read_text())
    prior = ext/'lean-result.json'
    require(sha(prior) == initial['extension_receipt_sha256'] ==
            sha(sup/'extension'/prior.name), 'extension receipt')
    old = json.loads(prior.read_text())
    for directory, source, hashes in [
        (starts, sup/'starts', initial['source_sha256']),
        (ext, sup/'extension', old['source_sha256']),
        (base, sup, old['base_sha256'])
    ]:
        for f, digest in hashes.items():
            require(sha(source/f) == digest and (directory/f).with_suffix('.olean').is_file(), f)
    lean = Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1/bin/lean'
    require(subprocess.check_output([lean, '--version'], text=True).strip() == old['lean'], 'Lean version')
    require(set(here.glob('*.lean')) == {here/(x+'.lean') for x in order}, 'modules')
    work = Path(tempfile.mkdtemp(prefix='bridges-', dir=starts))
    print('Build in', work, flush=True)
    libs = [work, starts, ext, base, root/'.lake/build/lib/lean',
            *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    hashes, reports = {}, {}

    def check(name, expect=True):
        job = subprocess.run([lean, '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                              '-DwarningAsError=true', '-o', name+'.olean', name+'.lean'],
                             cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=900)
        (work/(name+'.log')).write_text(job.stdout)
        require((job.returncode == 0) == expect, name+' '+job.stdout[:1500])
        return job.stdout

    for name in order:
        print(name, flush=True)
        src = here/(name+'.lean')
        dest = work/src.name
        hashes[src.name] = sha(src)
        dest.write_bytes(src.read_bytes())
        result = check(name)
        require(sha(dest) == hashes[src.name] == sha(src), 'changed '+name)
        require('sorryAx' not in result and 'declaration uses' not in result, name)
        for th, axioms in re.findall(r"'(E137Cert\.[^']+)' depends on axioms: \[(.*?)\]", result):
            reports[th] = sorted(axioms.split(', '))
            require(set(reports[th]) <= {'propext','Classical.choice','Quot.sound'}, th)

    expected = (['PrimeCost.'+n for n in ('remove_peak','factorial_envelope','one_prime',
                                        'interval','totals','averaged')] +
                ['Reuse.'+n for n in ('sharpen','fits','transfer','reaches_old','gcd_guard',
                                     'split_height','neighbors','filtered')] +
                ['all_widths_from_local'])
    require(set(reports) == {'E137Cert.'+n for n in expected}, 'axiom reports')
    for mod, source, before, after, target in [
        ('LostWeight','Average','⟨0,467967,','⟨0,467966,','theorem totals'),
        ('FalseLower','ReuseHeight','[16,17,18','[17,17,18','theorem dyadic')
    ]:
        text = (work/(source+'.lean')).read_text()
        require(text.count(before) == 1, mod)
        # Check just the declaration whose arithmetic was falsified.
        end = text.index('by decide +kernel', text.index(target)) + len('by decide +kernel')
        space = 'PrimeCost' if source == 'Average' else 'Reuse'
        bad = text[:end].replace(before, after)+'\nend\nend E137Cert.'+space+'\n'
        (work/(mod+'.lean')).write_text(bad)
        result = check(mod, False)
        require('is false' in result and 'Tactic' in result, result[:500])

    record = dict(lean=old['lean'], starts_receipt_sha256=sha(previous), source_sha256=hashes,
                  axiom_reports=reports, altered_weight_rejected=True, altered_denominator_rejected=True,
                  scope='Conditional averaging from 44 local terms and transfer to the earlier pair list. '
                        'Neither the spectral specialization nor the completeness of the lists is certified.')
    (work/'result.json').write_text(json.dumps(record, indent=2, sort_keys=True)+'\n')
    print('Passed', len(reports), 'axiom reports and both negative controls.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('starts_build', type=Path)
    replay(parser.parse_args().starts_build)
