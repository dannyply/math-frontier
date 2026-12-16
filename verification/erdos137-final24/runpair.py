from concurrent.futures import ThreadPoolExecutor
import subprocess,pathlib
def job(i):
 args=['./pair','65000000',str(i),'12']
 p=subprocess.run(args,capture_output=True,text=True)
 pathlib.Path('pair%d.log'%i).write_text(p.stdout+p.stderr)
 print(p.stdout,p.stderr,flush=True)
 assert not p.returncode and p.stdout.endswith('passed 0\n') and not p.stderr
with ThreadPoolExecutor(6) as pool:list(pool.map(job,range(12)))
