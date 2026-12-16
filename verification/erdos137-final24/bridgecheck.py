from filter import bad
from pathlib import Path
lines=Path('bridge.log').read_text().splitlines()
assert lines[-1]=='passed '+str(len(lines)-2)
for line in lines[:-2]:
 tag,b,n=line.split()
 assert tag=='hit' and 8193<=int(b)<=50000
 n=int(n)
 assert bad(n+1) or bad(n-1)
print('bridge',lines[-2],len(lines)-2,'followups zero unresolved')
