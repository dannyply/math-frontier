#!/usr/bin/env python3
"""Modal CPU fan-out runner for Erdos #137 k=4 Family A (n == 9, 24 mod 36).
Enumerates all N = 2 * b * h^2 (b odd squarefree, b | h) with N * b^3.09 <= 2^124.50
(strictly covering EMW Thm 15.3's 2^124.426) and N + 1 odd powerful.
"""
import hashlib
import json
import pathlib
import subprocess
import time
import modal

HERE = pathlib.Path(__file__).resolve().parent
CPP_PATH = HERE / "erdos137_k4_famA.cpp"
H_EXP = "124.50"
B_MAX = 1_280_045  # strictly > 2^(123.50 / 6.09) = 1,280,042

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("clang")
    .add_local_file(str(CPP_PATH), "/app/erdos137_k4_famA.cpp", copy=True)
    .run_commands("clang++ -O3 -std=gnu++17 /app/erdos137_k4_famA.cpp -o /app/erdos137_k4_famA")
)

app = modal.App("erdos137-k4-famA")


def build_jobs():
    jobs = []

    def add_j_split(al, ah, bl, bh, n):
        for jj in range(n):
            jobs.append((al, ah, bl, bh, jj, n))

    # 3 a^2 <= 8 b => a_max <= 1848
    A_MAX = 1860
    add_j_split(1, 3, 1, 1, 32)
    add_j_split(1, 10, 2, 16, 16)
    add_j_split(1, 25, 17, 128, 16)
    add_j_split(1, 60, 129, 1024, 16)
    add_j_split(1, 215, 1025, 16384, 16)
    add_j_split(1, 845, 16385, 262144, 16)
    step = 50_000
    for bl in range(262145, B_MAX + 1, step):
        bh = min(bl + step - 1, B_MAX)
        jobs.append((1, A_MAX, bl, bh, 0, 1))
    return jobs


@app.function(image=image, cpu=1.0, timeout=1800, max_containers=100)
def run_shard(job):
    al, ah, bl, bh, jj, nj = job
    t0 = time.monotonic()
    cmd = [
        "/app/erdos137_k4_famA",
        str(al), str(ah), str(bl), str(bh), str(jj), str(nj), H_EXP,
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
    out_dir = HERE / "results_famA"
    out_dir.mkdir(exist_ok=True)
    t0 = time.monotonic()
    all_hits, manifest = [], []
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
    print(f"\nDONE FamA: {len(all_hits)} raw hits, {total_cpu:.1f} CPU-s, {time.monotonic()-t0:.1f}s wall.")
