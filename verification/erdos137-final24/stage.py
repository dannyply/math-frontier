"""Offline single-index adapter and strict collector. No networking."""
import sys,subprocess,re,json,time
from pathlib import Path
from hashlib import sha256
from manifest import read,digest
assert __debug__
rows=read()
binding=digest()
assert json.load(open('bindings.json'))==binding
def validate(row):
 i=row['index']
 assert type(i)==int and 0<=i<len(rows) and row['args']==list(rows[i])
 assert row['inputs']==binding and re.fullmatch('[0-9a-f]{64}',row['binary'])
 assert row['exit']==0 and row['stderr']=='' and row['seconds']>0
 raw=row['stdout']
 assert raw.endswith('\n') and row['sha256']==sha256(raw.encode()).hexdigest()
 lines=raw.split('\n')[:-1]
 assert lines and lines[-1]=='passed '+str(len(lines)-1)
 out=[]
 for line in lines[:-1]:
  assert re.fullmatch(r'hit [1-9][0-9]* [1-9][0-9]*',line)
  _,b,n=line.split();b,n=int(b),int(n)
  case,lo,hi,j,stride=rows[i]
  assert lo<=b<=hi and n>=4
  out.append((case,b,n))
 return out
def run(i):
 assert 0<=i<len(rows)
 binary=Path('lattice_opt')
 h=sha256(binary.read_bytes()).hexdigest()
 t=time.monotonic()
 r=subprocess.run(['./lattice_opt',*map(str,rows[i])],capture_output=True,timeout=3500)
 row=dict(index=i,args=list(rows[i]),inputs=binding,binary=h,exit=r.returncode,seconds=time.monotonic()-t,stderr=r.stderr.decode(),stdout=r.stdout.decode(),sha256=sha256(r.stdout).hexdigest())
 validate(row)
 return row
def collect(path):
 seen=set();hits=set();binaries=set()
 for line in open(path):
  row=json.loads(line);hits.update(validate(row))
  assert row['index'] not in seen
  seen.add(row['index']);binaries.add(row['binary'])
 assert seen==set(range(len(rows))) and len(binaries)==1
 print('coverage',len(seen),'distinct hits',len(hits),'binary',binaries.pop())
 for h in sorted(hits):print('review',*h)
 if hits:raise SystemExit('hits require certified exclusion')
if __name__=='__main__':
 if sys.argv[1]=='collect':collect(sys.argv[2])
 else:print(json.dumps(run(int(sys.argv[1]))))
