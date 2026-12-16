"""Bind the independent counts for Sections 8 and 10 to the paper's input records."""
import re
from pathlib import Path
from math import isqrt
from sys import argv

here=Path(__file__).resolve().parent
new=Path(argv[1]) if len(argv)>1 else here
old=here.parent/'erdos137-final24'
large=here.parent/'erdos137-large-k'
lean=here.parents[1]/'papers/powerful-products/supplementary/extension/Envelope.lean'

def require(test,what):
    if not test:raise ValueError(what)

# Squarefree pairs and denominator trials in the two continued-fraction ranges.
lines=(new/'farey.txt').read_text().splitlines()
require(len(lines)==16 and lines[:2]==['control 8 3758','control 31 15100'],'direct tests')
def read_counts(name):
    row=(old/name).read_text()
    require(row.endswith('passed 0\n'),'missing terminal count')
    m=re.search(r'pairs (\d+) (?:tests|tested) (\d+) unresolved 0 cpu ',row)
    require(m,'bad original record')
    return tuple(map(int,m.groups()))
def summary(row,prefix):
    lo,hi,pairs,tests,forced,placement=map(int,row.split())
    require((lo,hi)==prefix and 0<=forced<=tests and 0<=placement<=tests-forced,'trial summary')
    return pairs,tests
require(summary(lines[2],(29,32))==read_counts('cf.log')==(1662576,792667),'second band')
P=T=extra=0
for j,row in enumerate(lines[3:15]):
    tag,part,pairs,inside,over=row.split()
    require(tag=='part' and int(part)==j and min(int(inside),int(over))>=0,'partition')
    require((int(pairs),int(inside)+int(over))==read_counts(f'pair{j}.log'),f'part {j}')
    P+=int(pairs)
    T+=int(inside)
    extra+=int(over)
require(summary(lines[-1],(11,28))==(P,T+extra)==(245316345,47396865),'first band')
require((T,extra)==(47234026,162839),'denominator cut')
require((new/'starts.txt').read_text().split()==['499999999','5731'],'small starts')
print('Continued fractions:',P,'pairs,',T,'in range,',extra,'additional trials. All 12 parts agree.')
# Recount all anchor primes and multipliers using a separate prime sieve.
mark=bytearray(b'\1')*500001
for i in range(2,isqrt(500000)+1):
    if mark[i]: mark[i*i::i]=bytes((500000-i*i)//i+1)
original=(large/'cubes.txt').read_text()+(large/'referee/bonus.txt').read_text()
require((large/'cubes.txt').read_bytes()==(large/'referee/replay-cubes.txt').read_bytes(),'replay log')
ranges=[tuple(map(int,b)) for b in re.findall(r'⟨(\d+),(\d+),([1-9]\d*),',lean.read_text())]
records=(new/'large.txt').read_text().splitlines()
require(len(records)==len(ranges)==len(original.splitlines())==7,'band count')
total=0
for values,line,expected in zip(records,original.splitlines(),ranges[::-1],strict=True):
    a,b,c,n,count,lt,ls,rt,rs=map(int,values.split())
    require((a,b,c)==expected and 500000**3>c,'band bounds')
    require(line==f'{a}-{b} cap={c} primes={n} multiples={count} unresolved_sides=0','original counts')
    ns=[c//(p**3) for p in range(a,len(mark)) if mark[p] and p**3<=c]
    require(len(ns)==n and sum(ns)==count==lt+ls==rt+rs and min(lt,ls,rt,rs)>=0,'side counts')
    total+=count
require(total==116961675065,'all seven bands')
print('Both sides checked for',total,'prime-multiplier pairs across all seven bands.')
