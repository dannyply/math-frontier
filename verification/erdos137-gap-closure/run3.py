import subprocess,concurrent.futures,time,json
from shards import shards
def execute(t):
 start=time.monotonic()
 s=subprocess.run(['./binaries/k6',*map(str,t)],text=True,capture_output=True,check=True,timeout=110)
 lines=s.stdout.splitlines()
 assert lines[-1]==f"passed {len(lines)-1}"
 return t,round(time.monotonic()-start,4),lines[:-1]
if __name__=='__main__':
 jobs=[(P,a,min(b,10000),j,n) for P,a,b,j,n in shards(3)if a<=10000]
 start=time.monotonic()
 with concurrent.futures.ThreadPoolExecutor(4) as ex,open('P3.jsonl','w')as f:
  for row in ex.map(execute,jobs):
   print(json.dumps(row),file=f,flush=True)
 print('P3',len(jobs),round(time.monotonic()-start,4))
