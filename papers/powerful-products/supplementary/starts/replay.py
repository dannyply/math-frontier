"""Replay all 477 start intervals and connect them to the existing implication."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
ext = here.parent/'extension'
root = here.parents[3]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('extension_build', type=Path)
args = parser.parse_args()
build = args.extension_build.resolve(strict=True)
work = Path(tempfile.mkdtemp(prefix='starts-',dir=build))
print('Starts build:',work,flush=True)

def check(ok,label):
    if not ok:
        raise ValueError(label)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

record = json.loads((build/'lean-result.json').read_text())
check(record == json.loads((ext/'lean-result.json').read_text()), 'extension receipt')
for folder, key in [(ext,'source_sha256'), (here.parent,'base_sha256')]:
    for f,h in record[key].items():
        check(sha(folder/f)==h, f)
tc = Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
lean = tc/'bin/lean'
check(subprocess.check_output([lean,'--version'],text=True).strip()==record['lean'],'toolchain')
libs = [work,build,build.parent,root/'.lake/build/lib/lean',
        *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)))
order = ['ScanBits', *[f'SlabGroup{i:02}' for i in range(20)],'ScanData','ScanSound','ScanApply','AfterScan']
check(set(here.glob('*.lean'))=={here/(n+'.lean') for n in order},'unexpected modules')
hashes = {f.name:sha(f) for f in here.glob('*.lean')}

def run(name, ok=True):
    p = subprocess.run([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                        '-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                       cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       text=True,timeout=1200)
    (work/(name+'.log')).write_text(p.stdout)
    check((p.returncode==0)==ok, name+' '+p.stdout[:1300])
    return p.stdout

reports = {}
for name in order:
    print(name,flush=True)
    f = name+'.lean'
    (work/f).write_bytes((here/f).read_bytes())
    check(sha(work/f)==hashes[f], f)
    log = run(name)
    check('declaration uses ' not in log, name)
    for th,axs in re.findall(r"'(E137Cert\.[^']+)' depends on axioms: \[(.*?)\]",log):
        reports[th] = sorted(axs.split(', '))
        check(set(reports[th]) <= {'propext','Classical.choice','Quot.sound'}, th)
    for th in re.findall(r"'(E137Cert\.[^']+)' does not depend on any axioms",log):
        reports[th] = []
check(set(reports)=={'E137Cert.Starts.all_slabs','E137Cert.Starts.verified',
                      'E137Cert.small_starts','E137Cert.all_widths_after_scan'}, 'axiom reports')

group = (here/'SlabGroup00.lean').read_text().splitlines()
first = next(row for row in group if row.startswith('theorem slab0 '))
check(first.count('(13008,241),')==1, 'first exceptional position')
damaged = first.replace('(13008,241),','')
(work/'Missing.lean').write_text('\n'.join(group[:5]+[damaged,'end E137Cert.Starts'])+'\n')
log = run('Missing',False)
check('is false' in log and 'Tactic' in log, 'missing-witness control did not fail as intended')
result = dict(lean=record['lean'],extension_receipt_sha256=sha(build/'lean-result.json'),
              source_sha256=hashes,axiom_reports=reports,missing_witness_rejected=True,
              scope='Lean proof of the small-start premise and conditional deduction with 13 premises.')
(work/'starts-result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print('All intervals passed. The damaged first interval failed as expected.')
