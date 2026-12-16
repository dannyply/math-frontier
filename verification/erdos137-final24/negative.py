import json,copy
from stage import *
row=json.load(open('sample.json'))
validate(row)
for k,x in [('exit',1),('stderr','bad'),('args',[]),('inputs',{}),('stdout',''),('stdout','passed 1\n'),('stdout','hit 3 8\npassed 0\n'),('stdout','passed 0\nextra\n')]:
 bad=copy.deepcopy(row)
 bad[k]=x
 if k=='stdout':bad['sha256']=sha256(x.encode()).hexdigest()
 try:validate(bad)
 except AssertionError:pass
 else:raise AssertionError(k)
try:collect('sample.json')
except AssertionError:pass
else:raise AssertionError('accepted missing indices')
print('footer, job, exit, coverage rejection controls passed')
