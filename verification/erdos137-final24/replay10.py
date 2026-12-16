from concurrent.futures import ThreadPoolExecutor
from stage import *
ids=[i for i,r in enumerate(rows) if r[0]==10 and r[2]<=8192]
with ThreadPoolExecutor(6)as pool,open('id10-replay.jsonl','w')as f:
 for row in pool.map(run,ids):
  assert validate(row)==[]
  print(json.dumps(row),file=f,flush=True)
print('replayed',len(ids))
