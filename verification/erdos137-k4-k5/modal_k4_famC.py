#!/usr/bin/env python3
"""Modal CPU fan-out runner for Erdos #137 k=4 Family C (final 2/36 classes: n == 12, 21 mod 36).
Mode 1 (n == 21 mod 36): N = 2*b*h^2 (b odd squarefree, b == 2 mod 3), N + 1 odd powerful, N*b^3.09 <= 2^143.12.
Mode 2 (n == 12 mod 36): N = 2*b*h^2 (b odd squarefree, b == 1 mod 3), N + 1 = 3*M' (M' odd powerful), N*b^3.09 <= 2^143.12.
"""
import hashlib
import json
import pathlib
import subprocess
import time
import modal

HERE = pathlib.Path(__file__).resolve().parent
CPP_PATH = HERE / "erdos137_k4_famC.cpp"
H_EXP = "143.12"
B_MAX = 9_930_005  # strictly > 2^(142.12 / 6.09) = 9,929,215

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("clang")
    .add_local_file(str(CPP_PATH), "/app/erdos137_k4_famC.cpp", copy=True)
    .run_commands("clang++ -O3 -std=gnu++17 /app/erdos137_k4_famC.cpp -o /app/erdos137_k4_famC")
)

app = modal.App("erdos137-k4-famC")


def build_jobs():
    jobs = []

    def add_j_split(mode, al, ah, bl, bh, n):
        for jj in range(n):
            jobs.append((mode, al, ah, bl, bh, jj, n))

    # 3 a^2 <= 8 b => a_max <= 5146
    A_MAX = 5160
    for mode in (1, 2):
        if mode == 2:
            add_j_split(2, 1, 3, 1, 1, 128)
            add_j_split(2, 1, 10, 2, 16, 32)
        else:
            add_j_split(1, 1, 10, 2, 16, 64)
        add_j_split(mode, 1, 25, 17, 128, 64)
        add_j_split(mode, 1, 60, 129, 1024, 64)
        # Split [1025, 16384] into 4 bands x 32 j-shards
        for bl, bh in [(1025, 4096), (4097, 8192), (8193, 12288), (12289, 16384)]:
            add_j_split(mode, 1, 220, bl, bh, 32)
        # Split [16385, 262144] into 8 bands x 16 j-shards
        step_mid = 30720
        for bl in range(16385, 262145, step_mid):
            bh = min(bl + step_mid - 1, 262144)
            add_j_split(mode, 1, 850, bl, bh, 16)
        # Split [262145, 2000000] into chunks of 25,000 x 4 j-shards (~20s each)
        for bl in range(262145, 2_000_001, 25_000):
            bh = min(bl + 24_999, 2_000_000)
            add_j_split(mode, 1, 2320, bl, bh, 4)
        # Split [2000001, B_MAX] into chunks of 50,000 (~30-60s each)
        for bl in range(2_000_001, B_MAX + 1, 50_000):
            bh = min(bl + 49_999, B_MAX)
            jobs.append((mode, 1, A_MAX, bl, bh, 0, 1))
    return jobs


@app.function(image=image, cpu=1.0, timeout=1800, max_containers=100)
def run_shard(job):
    mode, al, ah, bl, bh, jj, nj = job
    t0 = time.monotonic()
    cmd = [
        "/app/erdos137_k4_famC",
        str(mode), str(al), str(ah), str(bl), str(bh), str(jj), str(nj), H_EXP,
    ]
    out = subprocess.check_output(cmd, text=True)
    dt = time.monotonic() - t0
    lines = out.strip().splitlines()
    assert lines and lines[-1] == f"passed {len(lines) - 1}", lines[-1]
    return {"job": list(job), "hits": lines[:-1], "elapsed": round(dt, 3)}


@app.local_entrypoint()
def main():
    src_sha = hashlib.sha256(CPP_PATH.read_bytes()).hexdigest()
    jobs = build_jobs()
    print(f"Source SHA-256: {src_sha}")
    print(f"Total shards: {len(jobs)} (H_exp={H_EXP}, B_MAX={B_MAX})", flush=True)
    out_dir = HERE / "results_famC"
    out_dir.mkdir(exist_ok=True)
    t0 = time.monotonic()
    all_hits, manifest = [], []
    total_cpu = 0.0
    for idx, res in enumerate(run_shard.map(jobs, order_outputs=False), 1):
        manifest.append(res)
        all_hits.extend(res["hits"])
        total_cpu += res["elapsed"]
        if res["hits"] or idx % 50 == 0 or idx >= len(jobs) - 5:
            print(
                f"[{idx:4d}/{len(jobs)}] job={res['job']} hits={len(res['hits'])} "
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
    print(f"\nDONE FamC: {len(all_hits)} raw hits, {total_cpu:.1f} CPU-s, {time.monotonic()-t0:.1f}s wall.")
