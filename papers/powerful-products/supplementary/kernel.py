"""Second kernel check for the preprint supplement after replay.sh.
Run with the directory printed by replay.sh. Does not edit the repository."""
from pathlib import Path
import argparse, json, os, re, resource, shutil, subprocess, sys, tempfile, time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build',type=Path)
args = parser.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[2]
sys.path.insert(0,str(root/'replay'))
from replay import scan_export, STANDARD_AXIOMS, EXPORT_ROOTS, NANODA_STACK_BYTES, sha256_file

def require(test,reason):
    if not test: raise ValueError(reason)

build=args.build.resolve()
work=Path(tempfile.mkdtemp(prefix='kernel-',dir=build))
print(work,flush=True)
require(shutil.disk_usage(work).free>1024**3,'insufficient temporary space')
lib=root/'.lake/build/lib/lean'
elan=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
env=dict(os.environ,LEAN_SYSROOT=str(elan),LEAN_PATH=os.pathsep.join(map(str,
    [build,lib,*sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')),elan/'lib/lean'])))
tools={}
for key,var,p in [('exporter','REPLAY_EXPORTER','lean4export'),('kernel','REPLAY_NANODA','bin/nanoda_bin')]:
    tools[key]=Path(os.environ.get(var,root/'replay/_tools'/p)).resolve(strict=True)
tool_hash={k:sha256_file(v) for k,v in tools.items()}
expected=json.loads((root/'replay/receipts/erdos137-small-widths.json').read_text())['tools']
for k,digest in tool_hash.items():
    require(digest==expected[k]['sha256'],k+' differs from the reference build')
mods=sorted(p.stem for p in here.glob('*.lean'))
sources={}
names=[]
for m in mods:
    f=m+'.lean'
    require((build/f).read_bytes()==(here/f).read_bytes(),f+' changed')
    require((build/(m+'.olean')).is_file(),m+' was not built')
    sources[f]=sha256_file(here/f)
    text=(here/f).read_text()
    suffix={'Branches':'Branches.','Descent':'Branches.','Stopping':'Branches.',
            'Sectors':'Sectors.','Cutoffs':'Cutoffs.'}.get(m,'')
    for n in re.findall(r'^theorem (\w+)',text,re.M):
        names.append('E137Cert.'+suffix+n)
require(len(names)==len(set(names)) and len(names)>535,'unexpected declaration list')
def run(cmd,**opts):
    return subprocess.run(cmd,env=env,cwd=work,timeout=1200,check=True,**opts)
(work/'AllProofs.lean').write_text(''.join('import '+m+'\n' for m in mods))
run([elan/'bin/lean','-j','2','-o','AllProofs.olean','AllProofs.lean'])
env['LEAN_PATH']=str(work)+os.pathsep+env['LEAN_PATH']
print('Exporting',len(names),'named theorems from',len(mods),'modules',flush=True)
export=work/'proofs.ndjson'
def limit():
    resource.setrlimit(resource.RLIMIT_FSIZE,(512*2**20,512*2**20))
start=time.monotonic()
with export.open('wb') as f:
    run([tools['exporter'],'AllProofs','--',*names,*EXPORT_ROOTS],stdout=f,preexec_fn=limit)
rec=scan_export(export)
declared=rec.pop('declared_names')
require(set(names)<=declared,'missing exported roots')
require(set(rec['axioms'])<=set(STANDARD_AXIOMS),'unexpected axioms')
elapsed_export=round(time.monotonic()-start,2)
print(rec['bytes'],'bytes,',rec['declarations'],'declarations, axioms',rec['axioms'],flush=True)
cfg={'export_file_path':str(export),'use_stdin':False,'permitted_axioms':STANDARD_AXIOMS,
     'unpermitted_axiom_hard_error':True,'unsafe_permit_all_axioms':False,'nat_extension':True,
     'string_extension':True,'num_threads':1,'pp_declars':[],'pp_to_stdout':True,
     'print_axioms':False,'print_success_message':True}
(work/'kernel.json').write_text(json.dumps(cfg))
start=time.monotonic()
r=run(['sh','-c',f'ulimit -s {NANODA_STACK_BYTES//1024} && exec "$0" "$@"',
       tools['kernel'],'kernel.json'],stdout=subprocess.PIPE,text=True)
print(r.stdout.strip(),flush=True)
m=re.fullmatch(r'Checked (\d+) declarations with no errors\n',r.stdout)
require(m is not None,'unexpected kernel response')
out=dict(scope='Independent Nanoda kernel check of named supplemental theorems. No statement comparison or C++ run.',
         tool_sha256=tool_hash,source_sha256=sources,export=rec,theorems=sorted(names),
         named_theorems=len(names),checked_declarations=int(m[1]),permitted_axioms=STANDARD_AXIOMS,
         elapsed_export_s=elapsed_export,elapsed_kernel_s=round(time.monotonic()-start,2),status='pass')
(work/'kernel-result.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
