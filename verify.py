"""Build the supplementary Lean modules against the pinned Mathlib checkout."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 verify.py /path/to/mathlib4")
mathlib = Path(sys.argv[1]).resolve()
revision = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() != revision:
    raise SystemExit("The Mathlib checkout has a different revision.")
env = os.environ.copy()
if "version 4.19.0," not in subprocess.check_output(["lean", "--version"], env=env, cwd=mathlib, text=True):
    raise SystemExit("Use Lean 4.19.0 on PATH.")
source = root / "lean"
files = {p.stem: p for p in source.glob("*.lean")}
deps = {}
for name, p in files.items():
    imports = re.findall(r"^import\s+(\S+)", p.read_text(), re.MULTILINE)
    deps[name] = set(imports).intersection(files)
built = set()
search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True, env=env).strip()
with tempfile.TemporaryDirectory() as build:
    env["LEAN_PATH"] = build + os.pathsep + search
    while len(built) != len(files):
        ready = sorted(n for n in files.keys() - built if deps[n] <= built)
        if not ready:
            raise SystemExit("The local imports contain a cycle.")
        for n in ready:
            print("Checking", n, flush=True)
            subprocess.run(["lean", "--root=" + str(source), "-o", str(Path(build)/(n + ".olean")), str(files[n])],
                           cwd=mathlib, env=env, check=True)
            built.add(n)
print(f"Verified {len(built)} modules.", flush=True)
