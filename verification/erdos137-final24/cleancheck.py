import re
from pathlib import Path
s=Path('FINAL24_REPORT.md').read_text()
for path in re.findall(r'\]\(([^)]+)\)',s):
 if path.startswith('https://'): continue
 assert Path(path).is_file(),path
assert len(re.findall(r'^\| \d+ \| (Open|Excluded)',s,re.M))==24
assert len(re.findall(r'^\| \d+ \| Excluded',s,re.M))==22
print('report links and 24 statuses verified')
