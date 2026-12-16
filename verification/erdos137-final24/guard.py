from pathlib import Path
from fractions import Fraction as F
from env import *
import re
assert __debug__
assert Path('low.log').read_text()=='passed 0\n'
assert re.fullmatch(r'direct matches 15100\npairs 1662576 tests 792667 unresolved 0 cpu [\d.]+\npassed 0\n',Path('cf.log').read_text())
assert Path('jobs.txt').read_text().split()==['29','32','310000000000000000','480','22000','31','31']
assert re.fullmatch(r'29-32 cap=310000000000000000 B=480 T=22000 R3=31 R2=31 singles=30461820 pairs=919467 triples=484752498 unresolved=0 cpu=[\d.]+\n',Path('sieve.log').read_text())
assert Path('control.log').read_text().splitlines()==['witness checks 46527 exclusions 1473 misses','CRT match 53 15295 37','CRT match 67 3979 97','CRT match 83 480 178']
assert ln(500000000)[0]>20 and ln(480000000)[1]<20
assert F(52,100)*(20+ln(10)[1])+2*ln(8)[1]<20-ln(10)[1]
assert (1+25*(20+ln(10)[1]))*28*1000<480000000-28
assert ln(310000000000000000)[0]>35
assert 2620000**3>310000000000000000 and 2620000**3<2**64
assert 50000**4<2**63
assert sum(int(Path(f'direct{i}.log').read_text().splitlines()[-1].split()[1])for i in range(12))==27657
from product import bound
rows=Path('FINAL24_REPORT.md').read_text().splitlines()
for k in range(11,29):
 row=next(x for x in rows if x.startswith('| '+str(k)+' | Excluded'))
 cap=int(row.split()[-2].replace(',',''))
 assert cap<=65000000 and bound(k)<ln(cap)[0]
print('exact report caps, analytic constants, low, CF, CRT, and direct evidence checked')
