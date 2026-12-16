"""Test data regeneration from the files in a source archive, without Git or Lean."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SUP = HERE.relative_to(ROOT)
MANIFESTS = ("witnesses.sha256", "partitions.sha256")
GENERATED = ("Four.lean", "ThreeFactor.lean", "Tail.lean", "Primes.lean",
             "MorePrimes.lean", "Manifest.lean", *MANIFESTS)
CONFIG = "verification/erdos137-final24/configs.json"


def verify(root):
    sup = root / SUP
    receipt = json.loads((HERE / "replay-summary.json").read_text())["sha256"]
    inputs = {CONFIG}
    for name in MANIFESTS:
        data = (HERE / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != receipt[name]:
            raise ValueError("manifest differs from original replay: " + name)
        inputs.update(row.split("  ", 1)[1] for row in data.decode().splitlines())
    for path in sorted(inputs):
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, root / path)
    (sup / "extension").mkdir(parents=True)
    for name in (*MANIFESTS, "emit.py", "partitions.py", "extension/filters.py",
                 "extension/Production.lean", "extension/Short.lean"):
        shutil.copyfile(HERE / name, sup / name)

    def run(script, damaged=None):
        # Run in the copy, with no external commands or inherited checkout.
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(sup / script)], cwd=root,
            env=dict(os.environ, MATH_FRONTIER=str(root), PATH=str(root / "empty")),
            capture_output=True, text=True, check=False)
        if damaged is None:
            if result.returncode:
                raise RuntimeError(result.stderr)
        elif not result.returncode or "input digest mismatch: " + damaged not in result.stderr:
            raise RuntimeError("expected digest rejection of " + damaged + "\n" + result.stderr)

    for script in ("emit.py", "partitions.py", "extension/filters.py"):
        run(script)
    for name in GENERATED:
        data = (sup / name).read_bytes()
        if (data != (HERE / name).read_bytes() or
                hashlib.sha256(data).hexdigest() != receipt[name]):
            raise ValueError("regeneration mismatch: " + name)
    print(f"{len(inputs)} distinct inputs. Six Lean files and both manifests match the original replay.")
    print("Production filters and short-interval bounds match the supplied Lean tables.")

    # A trailing blank would be harmless to a JSON parser. Reject it on provenance.
    for script, name in (("emit.py", "verification/erdos137-gap-closure/cert3.json"),
                         ("partitions.py", "verification/erdos137-final24/bindings.json"),
                         ("extension/filters.py", CONFIG)):
        path = root / name
        original = path.read_bytes()
        path.write_bytes(original + b" ")
        run(script, damaged=name)
        path.write_bytes(original)
        print("Rejected changed input:", name)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="erdos137-snapshot-") as folder:
        verify(Path(folder))
