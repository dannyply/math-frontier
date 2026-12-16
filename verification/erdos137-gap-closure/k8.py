from small import blocks
from collections import Counter
for k in range(6,12):
 c=Counter()
 for a,s in blocks(k):
  if any(s[i]==s[i+2]==s[i+4]==1 for i in range(k-4)):continue
  choices={(s[i],s[i-1]*s[i+1],(a+i)%5)for i in range(1,k-1) if (a+i)%2==0}
  if any((p,t)in [(1,3),(2,3),(2,1)]for p,t,r in choices):c['prior']+=1
  elif any(p in [3,6] and t==1 and r in [2,3]for p,t,r in choices):c['worker']+=1
  else:c['other']+=1
 print(k,c)
 if k<=8:assert not c['other']
