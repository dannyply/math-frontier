from pathlib import Path
from hashlib import sha256
import sys

G = Path('../erdos137-gap-closure')
R = G / 'referee'
expected = {}
for line in Path('INPUTS.sha256').read_text().splitlines():
    h, name = line.split('  ', 1)
    expected[Path(name).name] = h

repo_files = [
    G / s for s in 'model.py tuned.py bands.py refine.py residual.py small.py families.py GAP_REPORT.md k6.cpp P6.jsonl remaining6.txt P3.jsonl'.split()
] + [R / 'REFEREE_REPORT.md']

for p in repo_files:
    got = sha256(p.read_bytes()).hexdigest()
    assert got == expected[p.name], (p, got, expected[p.name])

print('prior in-repo inputs matched', len(repo_files))
