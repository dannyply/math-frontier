"""Independent kernel replay for the lattice reductions after replay.py.
Run with the extension build printed by replay.py. Does not edit the repository."""
from pathlib import Path
import argparse, json, os, re, shutil, subprocess, sys, tempfile, time, threading

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('build',type=Path)
parser.add_argument('--entry',type=Path,help='Only the entry, sign and descent proofs in this build')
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
previous=build.parent
starts=previous.parent
ext=starts.parent
base=ext.parent
receipt=json.loads((build/'result.json').read_text())
require(sha256_file(build/'result.json')==sha256_file(here/'result.json'), 'replay receipt')
require(sha256_file(previous/'result.json')==receipt['bridges_receipt_sha256'],'bridge receipt')
lib=root/'.lake/build/lib/lean'
elan=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains/leanprover--lean4---v4.33.1'
env=dict(os.environ,LEAN_SYSROOT=str(elan),LEAN_PATH=os.pathsep.join(map(str,
    [work,build,previous,starts,ext,base,lib,*sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')),elan/'lib/lean'])))
tools={}
for key,var,p in [('exporter','REPLAY_EXPORTER','lean4export'),('kernel','REPLAY_NANODA','bin/nanoda_bin')]:
    tools[key]=Path(os.environ.get(var,root/'replay/_tools'/p)).resolve(strict=True)
tool_hash={k:sha256_file(v) for k,v in tools.items()}
expected=json.loads((root/'replay/receipts/erdos137-small-widths.json').read_text())['tools']
for k,digest in tool_hash.items():
    require(digest==expected[k]['sha256'],k+' differs from the reference build')
mods=sorted(Path(f).stem for f in receipt['source_sha256'])
sources={}
names=[]
for m in mods:
    f=m+'.lean'
    require(sha256_file(here/f)==receipt['source_sha256'][f],f+' changed')
    require((build/(m+'.olean')).is_file(),m+' was not built')
    sources[f]=sha256_file(here/f)
    text=(here/f).read_text()
    require(sha256_file(build/f)==sources[f],f+' build input')
    suffix=re.search(r'^namespace (E137Cert(?:[.]\w+)*)$', text, re.M)[1]+'.'
    for n in re.findall(r'^theorem (\w+)',text,re.M):
        names.append(suffix+n)
    require((build/(m+'.olean')).stat().st_mtime_ns >= (here/f).stat().st_mtime_ns, 'object older than '+m)
# The height comparison for the two older workers uses the complete N.
reuse = here.parent/'bridges/ReuseHeight.lean'
record = json.loads((previous/'result.json').read_text())
require(sha256_file(reuse)==record['source_sha256'][reuse.name]==sha256_file(previous/reuse.name),
        'height source mismatch')
require((previous/'ReuseHeight.olean').is_file(), 'missing height proof')
sources['../bridges/'+reuse.name]=sha256_file(reuse)
mods.append('ReuseHeight')
names.extend('E137Cert.Reuse.'+name for name in ['sharpen', 'dyadic', 'fits'])
# AfterTails does not use AfterScan directly. Import all four roots on purpose.
links = ['E137Cert.all_widths','E137Cert.all_widths_after_scan','E137Cert.all_widths_from_local']
names.extend(links)
mods.extend(['AllWidths','AfterScan','AfterAverage'])
for dirname, filename, folder, parent, key in [
    ('bridges','result.json',previous,receipt,'bridges_receipt_sha256'),
    ('starts','starts-result.json',starts,record,'starts_receipt_sha256'),
    ('extension','lean-result.json',ext,json.loads((starts/'starts-result.json').read_text()),'extension_receipt_sha256')]:
    raw = folder/filename
    require(sha256_file(raw)==sha256_file(here.parent/dirname/filename)==parent[key],dirname+' receipt')
    for f,digest in json.loads(raw.read_text())['source_sha256'].items():
        require(sha256_file(here.parent/dirname/f)==digest and (folder==ext or sha256_file(folder/f)==digest),f+' different')
        require((folder/f).with_suffix('.olean').is_file(),f+' not built')
require('E137Cert.Lattice.all_widths_reduced' in names, 'missing reduced result')
require(len(names)==len(set(names)) and len(names)==65,'unexpected declaration list')
require({'E137Cert.Cube.cubes','E137Cert.Lattice.recover','E137Cert.Lattice.counts',
         'E137Cert.Lattice.three','E137Cert.Lattice.four'}<=set(names), 'missing roots')
module='LatticeProofs'
if args.entry:
    extra=args.entry.resolve(strict=True)
    require(extra.parent==build, 'wrong lattice parent')
    record=json.loads((extra/'result.json').read_text())
    require(sha256_file(extra/'result.json')==sha256_file(here.parent/'entry/result.json')
            and sha256_file(build/'result.json')==record['lattice_receipt_sha256'],'entry receipt')
    names,mods,sources=[],[],{}
    module='EntryProofs'
    for f,digest in record['source_sha256'].items():
        src=here.parent/'entry'/f
        require(sha256_file(src)==digest==sha256_file(extra/f),f+' different')
        obj=(extra/f).with_suffix('.olean')
        require(obj.is_file() and obj.stat().st_mtime_ns >= (extra/f).stat().st_mtime_ns, f+' missing or stale')
        sources[f]=digest
        mods.append(src.stem)
        names.extend('E137Cert.Entry.'+n for n in re.findall(r'^theorem (\w+)',src.read_text(),re.M))
    require(len(set(names))==len(names)==72, 'entry declaration list')
    require(set(record['axiom_reports'])<=set(names),'entry roots')
    env['LEAN_PATH']=str(extra)+os.pathsep+env['LEAN_PATH']

(work/(module+'.lean')).write_text(''.join('import '+m+'\n' for m in mods))
subprocess.run([elan/'bin/lean','-j1','-o',module+'.olean',module+'.lean'],
               cwd=work,env=env,timeout=600,check=True)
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

out=dict(scope='Lattice reductions, early loop models and the two older worker height cutoffs. Includes all four conditional deductions. Does not execute the searches or verify their premises.',
         tool_sha256=tool_hash,source_sha256=sources,export=rec,theorems=sorted(names),
         named_theorems=len(names),checked_declarations=int(m[1]),permitted_axioms=STANDARD_AXIOMS,
         replay_sha256=sha256_file(build/'result.json'),status='pass')
if args.entry:
    out['scope']='Entry lemmas, reduced pair and branch coverage in the model. No execution of C++.'
    out['replay_sha256']=sha256_file(extra/'result.json')
(work/'kernel-result.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
