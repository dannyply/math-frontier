"""One offline CPU job. Pass the zero-based line number from remaining6.txt.
Build k6 first as described in GAP_REPORT.md. Does not submit a job.
"""
import json,sys,subprocess,time
from pathlib import Path
root=Path(__file__).resolve().parent
jobs=[list(map(int,s.split()))for s in (root/'remaining6.txt').read_text().splitlines()]
assert __debug__ and len(jobs)==54 and len(sys.argv)==2
index=int(sys.argv[1])
assert 0<=index<len(jobs)
job=jobs[index]
t=time.monotonic()
p=subprocess.run([str(root/'binaries/k6'),*map(str,job)],capture_output=True,text=True,check=True)
lines=p.stdout.splitlines()
assert lines[-1]==f'passed {len(lines)-1}' and all(s.startswith('hit ')for s in lines[:-1])
print(json.dumps([job,round(time.monotonic()-t,4),lines[:-1]]))
