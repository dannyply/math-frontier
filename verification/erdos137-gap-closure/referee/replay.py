"""Replay completed C++ runs and compare recorded outputs, without starting the open jobs."""
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
p=Path('candidate')
def build(src,name):
 sp.run(['clang++','-O3','-std=gnu++17' if src in ['k6','cut'] else '-std=c++17','-fsanitize=undefined','-fno-sanitize-recover=all',str(p/(src+'.cpp')),'-o',name],check=True)
def check():
 assert (p/'control.txt').read_bytes()==Path('control.log').read_bytes()
 for job,expected in [('jobs','sieve'),('j33','s33')]:
  norm=lambda f:[r.split(' cpu=')[0] for r in f.read_text().splitlines()]
  assert norm(Path(job+'.log'))==norm(p/(expected+'.txt'))
 for t in ['3','6']:
  assert not Path('hi'+t+'.out').read_bytes() and Path('hi'+t+'.log').read_bytes()==(p/('cut'+t+'.log')).read_bytes()
 expected=[[j,hits+['passed '+str(len(hits))]] for j,_,hits in map(json.loads,(p/'P3.jsonl').read_text().splitlines())]
 assert expected==list(map(json.loads,Path('rerun3.jsonl').read_text().splitlines()))
 print('All sieve, control, cut and P3 records match')
def run():
 build('sieve','sieve')
 for j in ['jobs','j33']:
  with (p/(j+'.txt')).open() as inp,open(j+'.log','w') as out:sp.run(['./sieve'],stdin=inp,stdout=out,check=True)
 build('control','control')
 with open('control.log','w') as out:sp.run(['./control'],stdout=out,check=True)
 build('cut','cut')
 for t,l,h in [('3','10001','709330'),('6','100001','2559690')]:
  with open('hi'+t+'.out','w') as out,open('hi'+t+'.log','w') as err:sp.run(['./cut',t,l,h],stdout=out,stderr=err,check=True)
 build('k6','worker')
 def replay(row):
  j,_,hits=json.loads(row)
  assert j[0]==3
  return json.dumps([j,sp.check_output(['./worker',*map(str,j)],text=True).splitlines()])
 with ThreadPoolExecutor(2) as ex,open('rerun3.jsonl','w') as f:
  for x in ex.map(replay,(p/'P3.jsonl').read_text().splitlines()):print(x,file=f,flush=True)
if __name__=='__main__':
 import sys
 assert __debug__
 if sys.argv[1:]==['--run']:run()
 check()
