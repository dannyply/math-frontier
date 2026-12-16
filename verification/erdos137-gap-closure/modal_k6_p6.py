"""Run all 54 prepared P(N)=6 shards (b <= 100,000) on Modal to close k = 6, 7, 8."""
import json
import subprocess
import time
from pathlib import Path
import modal

app = modal.App("erdos137-k6-p6-closure")
image = (
    modal.Image.debian_slim(python_version="3.11")
    .apt_install("g++")
)


@app.function(image=image, cpu=2, memory=1024, timeout=3600)
def run_shard(job: list[int], src_text: str):
    src = Path("/tmp/k6.cpp")
    exe = Path("/tmp/k6")
    if not exe.exists():
        src.write_text(src_text)
        subprocess.run(
            ["g++", "-O3", "-std=gnu++17", "-ftrapv", str(src), "-o", str(exe)],
            check=True,
        )
    t0 = time.time()
    p = subprocess.run(
        [str(exe)] + [str(x) for x in job],
        capture_output=True,
        text=True,
        check=True,
    )
    dt = round(time.time() - t0, 4)
    hits = [line for line in p.stdout.splitlines() if line.startswith("hit ")]
    return [job, dt, hits]


@app.local_entrypoint()
def main():
    here = Path(__file__).resolve().parent
    src_text = (here / "k6.cpp").read_text()
    jobs = [list(map(int, line.split())) for line in (here / "remaining6.txt").read_text().splitlines() if line.strip()]
    t0 = time.time()
    print(f"Launching {len(jobs)} shards for P(N)=6 (b <= 100,000)...")
    rows = list(run_shard.starmap([(j, src_text) for j in jobs]))
    out_path = here / "P6.jsonl"
    out_path.write_text("".join(json.dumps(r) + "\n" for r in rows))
    total_cpu = sum(r[1] for r in rows)
    total_hits = sum(len(r[2]) for r in rows)
    print(f"DONE: {len(rows)} shards, {total_hits} raw hits, {total_cpu:.1f}s sum-time, {time.time() - t0:.1f}s wall.")
    print(f"Wrote {out_path}")
