from small import blocks
from collections import Counter
def open6(a,s):
 return not any((s[i],s[i+1]*s[i-1])in {(1,3),(2,3),(2,1)} or
  (s[i]==3 and s[i-1]==s[i+1]==1 and (a+i)%5 in (2,3))for i in range(1,len(s)-1)if (a+i)%2==0)
for k in range(6,12):
 out=[]
 for a,s in blocks(k):
  if any(s[i]==s[i+2]==s[i+4]==1 for i in range(k-4)):continue
  if open6(a,s):
   out.append(a)
   if k<=8:assert any(s[i]==6 and s[i-1]==s[i+1]==1 and (a+i)%5 in (2,3)for i in range(1,k-1))
 print(k,len(out),out if k<=7 else '')
