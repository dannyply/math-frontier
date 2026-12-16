"""Rebuild in an empty directory on top of the lattice replay."""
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
order = ("EntrySeed EntryMove EntryReduce EntryStart EntryTwo EntryCases EntryDiv "
         "EntrySign EntryPath EntryRays EntryJoin EntryBasis EntryGauss EntryCoverage EntryTest").split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay(lattice):
    lattice = lattice.resolve(strict=True)
    bridges = lattice.parent
    prior_lattice = lattice/'result.json'
    require(sha(prior_lattice) == sha(sup/'lattice'/'result.json'), 'lattice receipt')
    data = json.loads(prior_lattice.read_text())
    require(data['bridges_receipt_sha256']==sha(bridges/'result.json'), 'bridges predecessor')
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
        (lattice, sup/'lattice', data['source_sha256']),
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
    work = Path(tempfile.mkdtemp(prefix='entry-', dir=lattice))
    print('Build in', work, flush=True)
    libs = [work, lattice, bridges, starts, ext, base, root/'.lake/build/lib/lean',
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

    expected = ("reduce ordinary ramified evenCase oddOne halfCase path safe fourEntry "
                "oddEntry nineTen fullBasis represented dotRound gauss gaussHit oddCentre fourCentre lateCentre indexReal indexHalf tight").split()
    require(set(reports)=={'E137Cert.Entry.'+x for x in expected}, 'axiom reports')
    # Keep the ray, target, original degree and solution fixed. Alter the
    # final permitted norm or send the proof down the opposite child.
    test = (work/'EntryTest.lean').read_text()
    for name, a, b in [('WrongCut','1 5 (X+Y)','1 4 (X+Y)'),
                       ('WrongChild','apply Tested.left','apply Tested.right')]:
        require(test.count(a)==1,name)
        (work/(name+'.lean')).write_text(test.replace(a,b))
        msg = check(name, False)
        require('error' in msg and 'timeout' not in msg.lower() and 'unknown module' not in msg.lower()
                and 'unknownIdentifier' not in msg and 'out of memory' not in msg.lower(),name)
    result = dict(lean=old['lean'], source_sha256=hashes, lattice_receipt_sha256=sha(prior_lattice),
                  axiom_reports=reports, lowered_bound_rejected=True, wrong_child_rejected=True,
                  scope='Reduced ideals, pair identity, basis existence, Gauss reduction of spanning pairs and branch descent. Assumes stated height and selection inputs. Excludes worker implementation and finite enumeration.')
    (work/'result.json').write_text(json.dumps(result,indent=1,sort_keys=True)+'\n')
    print('Passed',len(reports),'axiom reports and both negative controls.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lattice', type=Path)
    replay(parser.parse_args().lattice)
