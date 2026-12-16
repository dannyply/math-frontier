from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import sys,json
assert __debug__
cuts={0:100000,1:150000,2:100000,3:150000,7:200000,8:200000,9:100000,10:50000,11:100000}
def plan():
 for i,H in cuts.items():
  steps=[64,64,64,64] if i in (0,1,2,3,7,8) else [32,32,32,32]
  for (a,b),s in zip([(1,32),(33,256),(257,2048),(2049,8192)],steps):
   for j in range(s):yield (i,a,b,j,s)
  width=1000 if i in (2,7,8) else 2000
  for a in range(8193,H+1,width):yield (i,a,min(a+width-1,H),0,1)
def coverage(rows):
 groups=defaultdict(lambda:defaultdict(list))
 for i,a,b,j,n in rows:
  assert i in cuts and 1<=a<=b<=cuts[i] and 0<=j<n<=100000
  groups[i][a,b,n].append(j)
 assert set(groups)==set(cuts)
 for i,H in cuts.items():
  left=1
  for (a,b,n),J in sorted(groups[i].items()):
   assert a==left and sorted(J)==list(range(n))
   left=b+1
  assert left==H+1
 return True
def read():
 rows=[tuple(map(int,line.split())) for line in Path('jobs910.txt').read_text().splitlines()]
 assert coverage(rows) and rows==list(plan())
 return rows
def digest():
 return {s:sha256(Path(s).read_bytes()).hexdigest()for s in ['lattice.cpp','common.h','cases.h','jobs910.txt','stage.py','manifest.py']}
if __name__=='__main__':
 if '--make' in sys.argv:
  Path('jobs910.txt').write_text(''.join(' '.join(map(str,t))+'\n'for t in plan()))
  Path('bindings.json').write_text(json.dumps(digest(),indent=2)+'\n')
 assert json.load(open('bindings.json'))==digest()
 rows=read()
 for bad in [rows[1:],rows+rows[:1],rows[:-1],rows[:100]+rows[101:]]:
  try:coverage(bad)
  except AssertionError:pass
  else:raise AssertionError('coverage negative control')
 print('jobs',len(rows),'coverage and rejection controls passed')
 for i in cuts:print(i,sum(t[0]==i for t in rows))
