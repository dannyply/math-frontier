from concurrent.futures import ThreadPoolExecutor
import time,subprocess,json
from stage import rows,validate
start=time.monotonic()
def single(i):
 remaining=174-(time.monotonic()-start)
 if remaining<0.2:return
 try:
  r=subprocess.run(['python3','-B','stage.py',str(i)],check=True,timeout=remaining,capture_output=True,text=True)
 except subprocess.TimeoutExpired:return
 j=json.loads(r.stdout);validate(j)
 return j
if __name__=='__main__':
 # Timeout must kill the worker itself. Run stage in-process with a per-job deadline.
 import stage
 original=subprocess.run
 def limited(*a,**kw):
  remaining=174-(time.monotonic()-start)
  if remaining<0.2:raise subprocess.TimeoutExpired(a,0)
  kw['timeout']=remaining
  return original(*a,**kw)
 stage.subprocess.run=limited
 def one(i):
  try:return stage.run(i)
  except subprocess.TimeoutExpired:return
 ids=[i for i,r in enumerate(rows)if r[0]==10]
 with ThreadPoolExecutor(7)as pool,open('timed-replay.jsonl','w')as f:
  for row in pool.map(one,ids):
   if row:print(json.dumps(row),file=f,flush=True)
 print(time.monotonic()-start)
