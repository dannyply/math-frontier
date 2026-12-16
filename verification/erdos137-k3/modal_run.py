#!/usr/bin/env python3
"""Modal CPU fan-out runner for complete odd-center k=3 Erdos #137 closure.

Partitions b in [1, 3_081_255] (both Mode 1: b==1 mod 4 and Mode 2: b==3 mod 4)
at H_exp = 131.30 (N * b^3.09 <= 2^131.30, strictly covering EMW Thm 15.3's 2^131.2705)
into independent CPU shards, runs them in parallel on Modal, and verifies completeness.

Run with:
    uvx --from modal modal run modal_run.py
    uvx --from modal modal run modal_run.py --dry-run   # inspect shard count only
"""
import hashlib
import json
import pathlib
import subprocess
import time
import modal

HERE = pathlib.Path(__file__).resolve().parent
CPP_PATH = HERE / "erdos137_odd.cpp"
H_EXP = "131.30"
B_MAX = 3_081_255  # strictly > 2^(131.2705 / 6.09) = 3,081,254.05

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("clang")
    .add_local_file(str(CPP_PATH), "/app/erdos137_odd.cpp", copy=True)
    .run_commands("clang++ -O3 -std=gnu++17 /app/erdos137_odd.cpp -o /app/erdos137_odd")
)

app = modal.App("erdos137-odd-k3-closure")


def build_jobs():
    """Exact gap-free partition of (mode, al, ah, bl, bh, jj, nj)."""
    jobs = []

    def add_j_split(mode, al, ah, bl, bh, n):
        for jj in range(n):
            jobs.append((mode, al, ah, bl, bh, jj, n))

    # Mode 1: b == 1 (mod 4), 3 a^2 <= 4 b => a_max <= 2027
    A1 = 2030
    add_j_split(1, 1, 2, 1, 1, 128)
    add_j_split(1, 1, 10, 2, 16, 16)
    add_j_split(1, 1, 20, 17, 128, 16)
    add_j_split(1, 1, 50, 129, 1024, 16)
    add_j_split(1, 1, 160, 1025, 16384, 16)
    add_j_split(1, 1, 600, 16385, 262144, 16)
    # Upper b-range in chunks of 50,000 (~25s per shard)
    step = 50_000
    for bl in range(262145, B_MAX + 1, step):
        bh = min(bl + step - 1, B_MAX)
        jobs.append((1, 1, A1, bl, bh, 0, 1))

    # Mode 2: b == 3 (mod 4), 3 a^2 <= b => a_max <= 1014
    A2 = 1020
    add_j_split(2, 1, 10, 3, 15, 32)
    add_j_split(2, 1, 20, 16, 128, 16)
    add_j_split(2, 1, 40, 129, 1024, 16)
    add_j_split(2, 1, 100, 1025, 16384, 16)
    add_j_split(2, 1, 310, 16385, 262144, 16)
    # Upper b-range in chunks of 50,000 (~85s per shard)
    for bl in range(262145, B_MAX + 1, step):
        bh = min(bl + step - 1, B_MAX)
        jobs.append((2, 1, A2, bl, bh, 0, 1))

    return jobs


@app.function(image=image, cpu=1.0, timeout=1800, max_containers=100)
def run_shard(job):
    mode, al, ah, bl, bh, jj, nj = job
    t0 = time.monotonic()
    cmd = [
        "/app/erdos137_odd",
        str(mode), str(al), str(ah), str(bl), str(bh), str(jj), str(nj), H_EXP,
    ]
    out = subprocess.check_output(cmd, text=True)
    dt = time.monotonic() - t0
    lines = out.strip().splitlines()
    assert lines and lines[-1] == f"passed {len(lines) - 1}", f"Bad footer: {lines[-1] if lines else 'EMPTY'}"
    return {
        "job": list(job),
        "hits": lines[:-1],
        "elapsed": round(dt, 3),
    }


@app.local_entrypoint()
def main(dry_run: bool = False):
    src_sha = hashlib.sha256(CPP_PATH.read_bytes()).hexdigest()
    jobs = build_jobs()
    print(f"Source SHA-256: {src_sha}")
    print(f"Total shards: {len(jobs)} (H_exp={H_EXP}, B_MAX={B_MAX})")
    if dry_run:
        return

    out_dir = HERE / "results"
    out_dir.mkdir(exist_ok=True)
    t0 = time.monotonic()
    all_hits = []
    manifest = []
    total_cpu = 0.0

    for idx, res in enumerate(run_shard.map(jobs, order_outputs=False), 1):
        manifest.append(res)
        all_hits.extend(res["hits"])
        total_cpu += res["elapsed"]
        if res["hits"] or idx % 20 == 0 or idx == len(jobs):
            print(
                f"[{idx:3d}/{len(jobs)}] job={res['job']} hits={len(res['hits'])} "
                f"t={res['elapsed']:.1f}s cpu={total_cpu:.0f}s wall={time.monotonic()-t0:.0f}s",
                flush=True,
            )

    (out_dir / "hits.txt").write_text("\n".join(sorted(all_hits)) + ("\n" if all_hits else ""))
    (out_dir / "manifest.json").write_text(
        json.dumps(
            {
                "source_sha256": src_sha,
                "H_exp": H_EXP,
                "B_MAX": B_MAX,
                "num_shards": len(jobs),
                "total_hits": len(all_hits),
                "total_cpu_s": round(total_cpu, 2),
                "wall_s": round(time.monotonic() - t0, 2),
                "shards": manifest,
            },
            indent=2,
        )
    )
    print(f"\nDONE: {len(all_hits)} raw hits, {total_cpu:.1f} CPU-s, {time.monotonic()-t0:.1f}s wall.")
    print("Run `python3 verify_witnesses.py results/hits.txt` to certify every pair.")
