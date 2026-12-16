from concurrent.futures import ThreadPoolExecutor
import subprocess,json,time
def jobs():
 for a,b,s in [(1,32,16),(33,256,16),(257,2048,16),(2049,8192,12),(8193,10000,6)]:
  for j in range(s):yield [6,a,b,j,s]
def run(job):
 start=time.monotonic()
 r=subprocess.run(['./lattice',*map(str,job)],timeout=170,text=True,capture_output=True,check=True)
 lines=r.stdout.splitlines()
 assert not r.stderr and lines[-1]=='passed '+str(len(lines)-1)
 return [job,round(time.monotonic()-start,4),r.stdout]
if __name__=='__main__':
 start=time.monotonic()
 with ThreadPoolExecutor(5) as pool,open('local6.jsonl','w')as f:
  for row in pool.map(run,jobs()): print(json.dumps(row),file=f,flush=True)
 print('seconds',time.monotonic()-start)
