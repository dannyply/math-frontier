from math import isqrt
from model import primes
def run():
 survivors=[]
 tested=0
 for b in range(9930007,10538838,2):
  N=2*b**3
  if N%9 not in (2,7) or N%5 not in (2,3):continue
  a=N-(N%5)
  if (a%36) not in (0,12,19,31):continue
  tested+=1
  if any(0<=(p-a%p)%p<=5 and (a+(p-a%p)%p)%(p*p) for p in primes[3:]+[13159,17579]):continue
  survivors.append((b,a))
 print(tested,len(survivors),survivors[:4])
 return survivors
if __name__=="__main__":
 assert all(p%i for p in [13159,17579] for i in range(2,isqrt(p)+1))
 assert not run()
