from concurrent.futures import ThreadPoolExecutor
import subprocess,time,json,pathlib
rec=json.load(open('configs.json'))
cut=[100000,150000,100000,150000,9930005,9930005,10000,200000,200000,100000,50000,100000]
def job(i):
 t=time.monotonic()
 p=subprocess.run(['./direct',str(i),str(cut[i]+1),str(rec[i][4]),'0','1'],text=True,capture_output=True,timeout=175)
 assert p.returncode==0 and not p.stderr
 raw=p.stdout.splitlines()
 assert raw[-1]=='passed '+str(len(raw)-2)
 pathlib.Path('direct%d.log'%i).write_text(p.stdout)
 print(i,round(time.monotonic()-t,2),raw[-2:],flush=True)
if __name__=='__main__':
 with ThreadPoolExecutor(5) as pool:list(pool.map(job,range(12)))
