"""Clean build, goal checks and kernel replay with the bundled Lean tools."""
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

modules = "Basic Enum Ring Layout Cuts Hitting Trees Degree Glue Cert FamilyA FamilyB Assembly Linial8".split()
root = Path(__file__).resolve().parent
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
if Path(lean).is_file():
    lean = str(Path(lean).resolve())
subprocess.run([lean, "--version"], cwd=root, check=True)
version = subprocess.check_output([lean, "--short-version"], cwd=root, text=True).strip()
if version != "4.19.0":
    sys.exit(f"Expected Lean 4.19.0, got {version}")

flags = ["-t", "0", "-DwarningAsError=true"]
print("Lean options:", *flags, flush=True)


def run(env, label, *args):
    print(f"Checking {label}", flush=True)
    start = time.monotonic()
    proc = subprocess.run([lean, *flags, *args], cwd=root, env=env)
    print(f"  exit={proc.returncode} elapsed={time.monotonic()-start:.2f}s", flush=True)
    if proc.returncode:
        sys.exit(proc.returncode)


with tempfile.TemporaryDirectory(prefix="linial8-") as output:
    env = dict(os.environ, LEAN_PATH=output)
    for name in modules:
        run(env, name, "-o", str(Path(output) / (name + ".olean")), name + ".lean")
    run(env, "original targets, k=2 and the leaf definition", "audit/Targets.lean")
    run(env, "kernel replay and axiom allowlist", "--run", "audit/Replay.lean", *modules)
print("All modules, target checks, kernel replay and axiom checks passed.")
