"""Second kernel check for the preprint supplement after replay.py.
Run with the extension build printed by replay.py. Does not edit the repository."""
from pathlib import Path
import argparse, json, os, re, resource, shutil, subprocess, sys, tempfile, time, threading

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build',type=Path)
parser.add_argument('--linked',action='store_true',
    help='Include the arithmetic sources and the final implication via a diskless pipe')
args = parser.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[3]
sys.path.insert(0,str(root/'replay'))
from replay import scan_export, STANDARD_AXIOMS, EXPORT_ROOTS, NANODA_STACK_BYTES, sha256_file

def require(test,reason):
    if not test: raise ValueError(reason)

build=args.build.resolve()
work=Path(tempfile.mkdtemp(prefix='kernel-',dir=build))
print(work,flush=True)
if not args.linked:
    require(shutil.disk_usage(work).free>1024**3,'insufficient temporary space')
lib=root/'.lake/build/lib/lean'
elan=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
env=dict(os.environ,LEAN_SYSROOT=str(elan),LEAN_PATH=os.pathsep.join(map(str,
    [build,build.parent,lib,*sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')),elan/'lib/lean'])))
tools={}
for key,var,p in [('exporter','REPLAY_EXPORTER','lean4export'),('kernel','REPLAY_NANODA','bin/nanoda_bin')]:
    tools[key]=Path(os.environ.get(var,root/'replay/_tools'/p)).resolve(strict=True)
tool_hash={k:sha256_file(v) for k,v in tools.items()}
expected=json.loads((root/'replay/receipts/erdos137-small-widths.json').read_text())['tools']
for k,digest in tool_hash.items():
    require(digest==expected[k]['sha256'],k+' differs from the reference build')
mods=['KernelFilter', 'Production', 'Decompose', 'InfiniteTail', 'CubeBands', 'Bands', 'Envelope', 'Pairs', 'Short', 'Assembly','Coverage','TableNine','Carriers']
if args.linked:
    mods.extend(['SectionTwo','AllWidths'])
sources={}
names=[]
for m in mods:
    f=m+'.lean'
    require(sha256_file(here/f)==json.loads((build/'lean-result.json').read_text())['source_sha256'][f],f+' changed')
    require((build/(m+'.olean')).is_file(),m+' was not built')
    sources[f]=sha256_file(here/f)
    text=(here/f).read_text()
    suffix=re.search(r'^namespace (E137Cert(?:[.]\w+)*)$', text, re.M)[1]+'.'
    for n in re.findall(r'^theorem (\w+)',text,re.M):
        names.append(suffix+n)
    require((build/(m+'.olean')).stat().st_mtime_ns >= (here/f).stat().st_mtime_ns, 'object older than '+m)
require(len(names)==len(set(names)) and len(names)==(62 if args.linked else 57),
        'unexpected declaration list')
if args.linked:
    receipt=json.loads((build/'lean-result.json').read_text())
    require('E137Cert.all_widths' in names,'missing all-width root')
    for f,digest in receipt['source_sha256'].items():
        require(sha256_file(here/f)==digest and (build/f).with_suffix('.olean').is_file(),f)
        sources[f]=digest
    require(len(sources)==61,'incomplete sources')
    for f,digest in receipt['base_sha256'].items():
        require(sha256_file(here.parent/f)==digest and sha256_file(build.parent/f)==digest,f)
def run(cmd,**opts):
    return subprocess.run(cmd,env=env,cwd=work,timeout=1200,check=True,**opts)
module='AllWidths' if args.linked else 'AllProofs'
if not args.linked:
    (work/'AllProofs.lean').write_text(''.join('import '+m+'\n' for m in mods))
    run([elan/'bin/lean','-j','2','-o','AllProofs.olean','AllProofs.lean'])
    env['LEAN_PATH']=str(work)+os.pathsep+env['LEAN_PATH']
print('Exporting',len(names),'named theorems from',len(mods),'modules',flush=True)
export=work/'proofs.ndjson'
def limit():
    resource.setrlimit(resource.RLIMIT_FSIZE,(512*2**20,512*2**20))
start=time.monotonic()
command=[tools['exporter'],module,'--',*names,*EXPORT_ROOTS]
if not args.linked:
    with export.open('wb') as f:
        run(command,stdout=f,preexec_fn=limit)
    rec=scan_export(export)
elapsed_export=round(time.monotonic()-start,2)
cfg={'export_file_path':None if args.linked else str(export),'use_stdin':args.linked,'permitted_axioms':STANDARD_AXIOMS,
     'unpermitted_axiom_hard_error':True,'unsafe_permit_all_axioms':False,'nat_extension':True,
     'string_extension':True,'num_threads':1,'pp_declars':[],'pp_to_stdout':True,
     'print_axioms':False,'print_success_message':True}
(work/'kernel.json').write_text(json.dumps(cfg))
start=time.monotonic()
check=['sh','-c',f'ulimit -s {NANODA_STACK_BYTES//1024} && exec "$0" "$@"',
       tools['kernel'],'kernel.json']
if args.linked:
    # Split the same stream to the declaration scanner and the independent
    # kernel. No uncompressed or compressed export file goes to disk.
    require(shutil.disk_usage(work).free>384*2**20,'insufficient working space')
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
                    if shutil.disk_usage(work).free<256*2**20 or time.monotonic()-start>2400:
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
else:
    output=run(check,stdout=subprocess.PIPE,text=True).stdout
declared=rec.pop('declared_names')
require(set(names)<=declared,'missing exported roots')
require(set(rec['axioms'])<=set(STANDARD_AXIOMS),'unexpected axioms')
print(rec['bytes'],'bytes,',rec['declarations'],'declarations, axioms',rec['axioms'],flush=True)
print(output.strip(),flush=True)
m=re.fullmatch(r'Checked (\d+) declarations with no errors\n',output)
require(m is not None,'unexpected kernel response')
require(int(m[1])==rec["declarations"],"kernel and scanner counts differ")

out=dict(scope='Local scope. Conditional assembly using arithmetic hypotheses, the carrier count and supporting reductions. Excludes SectionTwo and AllWidths. No statement comparison or C++ run.',
         tool_sha256=tool_hash,source_sha256=sources,export=rec,theorems=sorted(names),
         named_theorems=len(names),checked_declarations=int(m[1]),permitted_axioms=STANDARD_AXIOMS,
         elapsed_export_s=elapsed_export,elapsed_kernel_s=round(time.monotonic()-start,2),status='pass')
if args.linked:
    out['scope']='Conditional all-width implication, including SectionTwo, AllWidths and the arithmetic imports. No Comparator check, external EMW proof or search certification.'
    out['base_sha256']=receipt['base_sha256']
    out['stream_seconds']=out.pop('elapsed_kernel_s')
    del out['elapsed_export_s']
(work/('linked-result.json' if args.linked else 'kernel-result.json')).write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
