from model import primes
def run():
 out=[]
 for b in range(9930007,10538838,2):
  if b%3==0:continue
  n=2*b**3
  # no width 6 to 11 with n strictly interior
  left=right=6
  for p in primes[4:]:
   r=n%p
   if r<=left and (n-r)%(p*p):left=r
   if p-r<=right and (n+p-r)%(p*p):right=p-r
   if min(left,right)<=1 or left+right<=6:break
  else:out.append(b)
 return out
if __name__=='__main__':
 out=run();print(len(out),out[:20])
