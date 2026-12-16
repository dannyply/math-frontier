import json
from pathlib import Path
def generate(cases):
 s=['// P, right, left, ceiling, b limit, b classes mod 210, center classes mod 44100','const Config cfg[]={']
 for p,t,u,e,b,A,N in cases:
  s.append('{%d,%d,%d,%d,%d,{%s},{%s}},'%(p,t,u,e,b,','.join(map(str,A)),','.join(map(str,N))))
 return '\n'.join(s+['};',''])
if __name__=='__main__':Path('cases.h').write_text(generate(json.loads(Path('configs.json').read_text())))
