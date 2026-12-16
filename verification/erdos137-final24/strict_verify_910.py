#!/usr/bin/env python3
"""Hardened standalone verifier for modal_910.jsonl (k = 9, 10 closure).
Rejects duplicate JSON keys, uses explicit ValueError (safe under python -O),
and verifies 100% shard coverage, single bit-identical binary, exit 0, empty stderr,
exact stdout SHA-256, and literal `passed <count>` footer on every record."""
import hashlib
import json
import re
import sys
from pathlib import Path


def no_dup_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        d[k] = v
    return d


def main():
    here = Path(__file__).resolve().parent
    binding = json.loads((here / "bindings.json").read_text(), object_pairs_hook=no_dup_pairs)
    expected = {}
    for line in (here / "remaining.txt").read_text().splitlines():
        if not line.strip():
            continue
        vals = list(map(int, line.split()))
        expected[vals[0]] = vals[1:]

    jsonl_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "modal_910.jsonl")
    seen = set()
    binaries = set()
    total_hits = 0
    total_seconds = 0.0

    for lineno, raw_line in enumerate(jsonl_path.read_text().splitlines(), 1):
        row = json.loads(raw_line, object_pairs_hook=no_dup_pairs)
        idx = row["index"]
        if type(idx) is not int or idx not in expected:
            raise ValueError(f"Line {lineno}: invalid index {idx!r}")
        if idx in seen:
            raise ValueError(f"Line {lineno}: duplicate index {idx}")
        if row["args"] != expected[idx]:
            raise ValueError(f"Line {lineno}: args mismatch for {idx}")
        if row["inputs"] != binding:
            raise ValueError(f"Line {lineno}: inputs binding mismatch for {idx}")
        if not re.fullmatch(r"[0-9a-f]{64}", str(row["binary"])):
            raise ValueError(f"Line {lineno}: bad binary hash for {idx}")
        if row["exit"] != 0 or row["stderr"] != "" or not (isinstance(row["seconds"], (int, float)) and row["seconds"] > 0):
            raise ValueError(f"Line {lineno}: execution failure on {idx}")
        out = row["stdout"]
        if not out.endswith("\n"):
            raise ValueError(f"Line {lineno}: stdout missing trailing newline on {idx}")
        if row["sha256"] != hashlib.sha256(out.encode()).hexdigest():
            raise ValueError(f"Line {lineno}: stdout sha256 mismatch on {idx}")
        lines = out.split("\n")[:-1]
        if not lines or lines[-1] != f"passed {len(lines) - 1}":
            raise ValueError(f"Line {lineno}: bad footer on {idx}: {lines[-1:]!r}")
        for hline in lines[:-1]:
            if not re.fullmatch(r"hit [1-9][0-9]* [1-9][0-9]*", hline):
                raise ValueError(f"Line {lineno}: malformed hit line {hline!r}")
            total_hits += 1
        seen.add(idx)
        binaries.add(row["binary"])
        total_seconds += row["seconds"]

    if seen != set(expected.keys()):
        raise ValueError(f"Coverage mismatch: got {len(seen)} of {len(expected)}")
    if len(binaries) != 1:
        raise ValueError(f"Expected 1 bit-identical binary, got {len(binaries)}")

    print(
        f"STRICT_VERIFY_PASSED: {len(seen)}/{len(expected)} shards, "
        f"binary={next(iter(binaries))[:16]}..., hits={total_hits}, "
        f"sum_cpu_s={total_seconds:.1f}"
    )


if __name__ == "__main__":
    main()
