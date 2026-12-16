import resource,subprocess,time
from directrun import cut
def cpu():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return r.ru_utime+r.ru_stime
for i in [0,1,2,3,7,8,9,10,11]:
 for a,b,j,n in [(1,32,127,2048),(33,256,181,2048),(257,2048,211,512),(2049,8192,167,512),(cut[i]-49,cut[i],0,1)]:
  t=cpu()
  r=subprocess.run(['./lattice_opt',*map(str,[i,a,b,j,n])],text=True,capture_output=True,check=True,timeout=120)
  assert not r.stderr and r.stdout.splitlines()[-1]=='passed '+str(len(r.stdout.splitlines())-1)
  print(i,a,b,j,n,round(cpu()-t,5),flush=True)
