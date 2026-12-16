import json,sys,math
from pathlib import Path
def primes(limit):
 a=bytearray(b'\1')*(limit+1)
 for p in range(2,limit+1):
  if a[p]:
   yield p
   if p*p<=limit:a[p*p::p]=bytes((limit-p*p)//p+1)
ps=list(primes(2000000))
def bad(n):
 for p in ps:
  if p**5>n:
   if math.isqrt(n)**2==n:return False
   a=round(n**(1/3))
   while a**3>n:a-=1
   while (a+1)**3<=n:a+=1
   return a**3!=n
  if n%p==0:
   n//=p
   if n%p:return True
   while n%p==0:n//=p
 return False
def verify(i):
 p,t,u,e,b,A,N=json.load(open('configs.json'))[i]
 lines=Path(f'direct{i}.log').read_text().splitlines()
 assert lines[-1]=='passed '+str(len(lines)-2)
 count=0
 for line in lines[:-2]:
  label,bv,n=line.split();n=int(n)
  assert label=='hit' and (n+1)%t==0 and (n-1)%u==0
  if not bad((n+1)//t)and not bad((n-1)//u):
   count+=1;print('unresolved',i,bv,n)
 print(i,lines[-2],len(lines)-2,'unresolved',count,flush=True)
 assert count==0
if __name__=='__main__':
 for i in range(12):verify(i)
