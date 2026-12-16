"""Build a short rational envelope from the independent finite spectral audit."""
import importlib.util
from pathlib import Path
from fractions import Fraction
base=Path(__file__).resolve().parent
src=base.parents[3]/'verification/erdos137-large-k/referee/audit.py'
if not __debug__:raise ValueError('run without -O')
spec=importlib.util.spec_from_file_location('refaudit',src)
a=importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
if not __debug__:raise ValueError('run without -O')
bands=[(360,439,12*10**16),(440,449,10**17),(450,459,17*10**15),
       (460,479,45*10**14),(480,509,13*10**14),(510,599,6*10**14),(600,1049,2*10**13)]
k=1050
while k<12000:
    n=min(12000,k*109//100)
    bands.append((k,n-1,0))
    k=n
data=[]
for start,end,cap in bands:
    maximum,at=max((a.check(k,*a.params(k)),k) for k in range(start,end+1))
    N=cap or start**3
    d=1024 if cap else 16
    e=(N**d).bit_length()-1
    numerator=-((-maximum*10**6)//1)
    assert maximum<=Fraction(numerator,10**6)<Fraction(e*69314718,d*10**8),(start,end,maximum,at,e,d)
    data.append([start,end,cap,numerator,d,e,at,str(maximum)])
    print(start,end,at,numerator,d,e,flush=True)
assert sum(b-a+1 for a,b,*_ in data)==11640
rows=',\n'.join('  ⟨'+','.join(str(n) for n in row[:6])+'⟩' for row in data)
assert rows==(base/'Envelope.lean').read_text().split('List Band := [\n')[1].split(']')[0]
print('Exact rational checks agree for 11,640 lengths in 36 intervals.')
