"""Exact cross-check of all b, including ineligible b, using this machine's compiled routines."""
import hashlib, json, os, subprocess, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def require(ok,why):
    if not ok:raise ValueError(why)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
cc=os.environ.get('CXX','clang++')
print(subprocess.check_output([cc,'--version'],text=True).splitlines()[0])
with tempfile.TemporaryDirectory() as tmp:
    for i,(name,limit,exp) in enumerate(zip(['odd','A','B','C'],
          [3081255,1280045,2935005,9930005],[13130,12450,13085,14312])):
        v=here.parent
        src=v/('erdos137-k3/erdos137_odd.cpp' if not i else 'erdos137-k4-k5/erdos137_k4_fam'+name+'.cpp')
        manifest=src.parent/('results' if not i else 'results_fam'+name)/'manifest.json'
        meta=json.loads(manifest.read_bytes())
        require(meta['B_MAX']==limit and int(meta['H_exp'].replace('.',''))==exp and
                meta['source_sha256']==sha(src),'pin')
        exe=Path(tmp)/('cap'+str(i))
        subprocess.run([cc,'-std=gnu++17','-O3','-ftrapv','-fsanitize=undefined',
            '-fno-sanitize-recover=all','-DCASE='+str(i),here/'height.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe])
        target=1<<exp
        last=0
        for line in raw.splitlines():
            a,b,x=line.split()
            lo,hi,floor=int(a),int(b),int(x,16)
            require(lo==last+1 and lo<=hi<=limit, 'missed interval')
            require(floor**100*lo**309>=target,(name,lo,hi))
            last=hi
        require(last==limit, 'end')
        print(name,limit,len(raw.splitlines()),hashlib.sha256(raw).hexdigest(),flush=True)
