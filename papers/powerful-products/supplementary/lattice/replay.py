"""Rebuild in an empty directory on top of the averaging replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sup = here.parent
root = here.parents[3]
order = "CubeBits CubePrime CubeData CubeSound CubeClosure ShortBounds Tails Routing Early Late EarlyLoops JobCounts AfterTails".split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay(bridges):
    bridges = bridges.resolve(strict=True)
    top = bridges/'result.json'
    require(sha(top) == sha(sup/'bridges'/top.name), 'averaging receipt')
    bridge = json.loads(top.read_text())
    starts = bridges.parent
    ext = starts.parent
    base = ext.parent
    previous = starts/'starts-result.json'
    require(sha(previous) == bridge['starts_receipt_sha256'] == sha(sup/'starts'/previous.name), 'small-start receipt')
    initial = json.loads(previous.read_text())
    prior = ext/'lean-result.json'
    require(sha(prior) == initial['extension_receipt_sha256'] ==
            sha(sup/'extension'/prior.name), 'extension receipt')
    old = json.loads(prior.read_text())
    for directory, source, hashes in [
        (bridges, sup/'bridges', bridge['source_sha256']),
        (starts, sup/'starts', initial['source_sha256']),
        (ext, sup/'extension', old['source_sha256']),
        (base, sup, old['base_sha256'])
    ]:
        for f, digest in hashes.items():
            require(sha(source/f) == digest and (directory/f).with_suffix('.olean').is_file(), f)
    lean = Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1/bin/lean'
    require(subprocess.check_output([lean, '--version'], text=True).strip() == old['lean'], 'Lean version')
    require(set(here.glob('*.lean')) == {here/(x+'.lean') for x in order}, 'modules')
    work = Path(tempfile.mkdtemp(prefix='lattice-', dir=bridges))
    print('Build in', work, flush=True)
    libs = [work, bridges, starts, ext, base, root/'.lake/build/lib/lean',
            *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    # Bind the abstract bands to the pinned original job descriptors.
    src = sup/'partitions.py'
    (work/src.name).write_bytes(src.read_bytes())
    subprocess.run([sys.executable, '-B', src.name], cwd=work, check=True,
                   env=dict(env, MATH_FRONTIER=str(root)), stdout=subprocess.PIPE)
    for fname in ('Manifest.lean', 'partitions.sha256'):
        require(sha(work/fname) == sha(sup/fname), 'regenerated '+fname)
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

    expected = (['Cube.'+n for n in ('sound_prime', 'in_grid', 'cubes')] +
                ['Lattice.'+n for n in ('round_height', 'b_bound', 'cutoffs', 'odd_tail',
                 'four_tail', 'odd_mode', 'four_mode', 'four_parts', 'four', 'three', 'tail', 'recover', 'earlier_loops',
                 'reduced_loops', 'reduced_half', 'counts', 'all_widths_reduced')])
    require(set(reports) == {'E137Cert.'+n for n in expected}, 'axiom reports')

    # Replay the original g1 on damaged data. Keep the grid checker unchanged.
    data = (work/'CubeData.lean').read_text()
    data = data[:data.index('def w2 :')]+'end E137Cert.Cube\n'
    match = re.search(r'0x[0-9a-f]+', data)
    word = int(match.group(), 16)
    # e=u=1, v=2: b=5. Delete only this witness, in bits 24..47.
    require(((word >> 24) & 0xffffff) != 0, 'missing original slot')
    lost = data[:match.start()] + hex(word & ~(0xffffff << 24)) + data[match.end():]
    # Omit the final u-row, even though every retained point still checks.
    last = data.rindex(',\n  [')
    short = data[:last] + ']\n' + data[data.index('theorem g1 :'):]
    for mod, bad in [('ZeroWitness', lost), ('MissingRow', short)]:
        (work/(mod+'.lean')).write_text(bad)
        result = check(mod, False)
        require('is false' in result and 'Tactic' in result and 'grid 1 1' in result, result[:500])

    record = dict(lean=old['lean'], bridges_receipt_sha256=sha(top), source_sha256=hashes,
                  partitions_sha256=sha(work/'partitions.sha256'), manifest_sha256=sha(work/'Manifest.lean'),
                  axiom_reports=reports, lost_witness_rejected=True, missing_row_rejected=True,
                  scope='Pure cubes through root 16000000, reduced lattice ranges, and earlier loop models. '
                        'The all-width implication still assumes the remaining searches and estimates.')
    (work/'result.json').write_text(json.dumps(record, indent=2, sort_keys=True)+'\n')
    print('Passed', len(reports), 'axiom reports and both negative controls.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bridges_build', type=Path)
    replay(parser.parse_args().bridges_build)
