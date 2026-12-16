"""Check retained local jobs and the exact indexed complement. Optionally collect results."""
from stage import *
from manifest import coverage
from collections import Counter
def records(path,allowed):
 done=set();bins=set();hits=set()
 for line in Path(path).read_text().splitlines():
  row=json.loads(line)
  hits.update(validate(row))
  i=row['index']
  assert i in allowed and i not in done
  done.add(i);bins.add(row['binary'])
 assert len(bins)==1
 print(path,len(done),'jobs',len(hits),'distinct hits',bins.pop())
 for h in sorted(hits):print('review',*h)
 if hits:raise SystemExit('hits require certified exclusion')
 return done
def main():
 local=records('local10.jsonl',{i for i,r in enumerate(rows) if r[0]==10})
 assert local=={i for i,r in enumerate(rows)if r[0]==10 and r[2]<=8192}
 import bridgecheck
 direct={i for i,r in enumerate(rows)if r[0]==10 and r[1]>=8193}
 assert all(rows[i][4]==1 for i in direct)
 needed=set(range(len(rows)))-local-direct
 out=Path('remaining.txt')
 if '--make' in sys.argv:out.write_text(''.join(' '.join(map(str,(i,*rows[i])))+'\n'for i in sorted(needed)))
 parts=[tuple(map(int,s.split()))for s in out.read_text().splitlines()]
 assert parts==[(i,*rows[i])for i in sorted(needed)]
 assert coverage([rows[i]for i in (local|direct)]+[r[1:]for r in parts])
 print('remaining',len(needed),sorted(Counter(r[1]for r in parts).items()))
 if len(sys.argv)>1 and sys.argv[1]!='--make':
  assert records(sys.argv[1],needed)==needed
  print('all results covered, no hits')
if __name__=='__main__':main()
