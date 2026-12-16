"""Run all 2,548 remaining shards for k = 9 and k = 10 on Modal, matching stage.py's exact audit schema."""
import hashlib
import json
import subprocess
import time
from pathlib import Path
import modal

HERE = Path(__file__).resolve().parent

app = modal.App("erdos137-final-k9-k10")
image = (
    modal.Image.debian_slim(python_version="3.11")
    .apt_install("g++", "libgmp-dev")
    .add_local_file(str(HERE / "lattice.cpp"), "/opt/src/lattice.cpp", copy=True)
    .add_local_file(str(HERE / "common.h"), "/opt/src/common.h", copy=True)
    .add_local_file(str(HERE / "cases.h"), "/opt/src/cases.h", copy=True)
    .run_commands(
        "g++ -O3 -std=gnu++17 -ftrapv /opt/src/lattice.cpp -lgmpxx -lgmp -o /opt/lattice_opt"
    )
)


@app.function(image=image, cpu=1, memory=1024, timeout=3600)
def run_shard(index: int, args: list[int], binding: dict):
    binary = Path("/opt/lattice_opt")
    bin_sha = hashlib.sha256(binary.read_bytes()).hexdigest()
    t0 = time.monotonic()
    r = subprocess.run(
        [str(binary), *[str(x) for x in args]],
        capture_output=True,
        timeout=3500,
    )
    dt = time.monotonic() - t0
    stdout_text = r.stdout.decode()
    stderr_text = r.stderr.decode()
    return {
        "index": index,
        "args": args,
        "inputs": binding,
        "binary": bin_sha,
        "exit": r.returncode,
        "seconds": dt,
        "stderr": stderr_text,
        "stdout": stdout_text,
        "sha256": hashlib.sha256(r.stdout).hexdigest(),
    }


@app.local_entrypoint()
def main():
    here = Path(__file__).resolve().parent
    binding = json.loads((here / "bindings.json").read_text())
    jobs = []
    for line in (here / "remaining.txt").read_text().splitlines():
        if not line.strip():
            continue
        vals = list(map(int, line.split()))
        jobs.append((vals[0], vals[1:]))
    t0 = time.time()
    print(f"Launching {len(jobs)} Modal shards for k = 9 and k = 10...")
    rows = list(run_shard.starmap([(idx, args, binding) for idx, args in jobs]))
    out_path = here / "modal_910.jsonl"
    out_path.write_text("".join(json.dumps(r) + "\n" for r in rows))
    total_cpu = sum(r["seconds"] for r in rows)
    total_hits = sum(
        len([ln for ln in r["stdout"].splitlines() if ln.startswith("hit ")])
        for r in rows
    )
    bad = [r["index"] for r in rows if r["exit"] != 0 or r["stderr"]]
    print(
        f"DONE: {len(rows)} shards, {total_hits} raw hits, {len(bad)} errors, "
        f"{total_cpu:.1f}s sum-time, {time.time() - t0:.1f}s wall."
    )
    print(f"Wrote {out_path}")
    if bad:
        raise RuntimeError(f"Failed shards: {bad[:10]}")
