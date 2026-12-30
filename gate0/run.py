"""Run fresh processes for fault injection, recovery and ordinary verification."""
import json
from pathlib import Path
import subprocess
import sys


def run(name, *args, expected=0):
    proc = subprocess.run([sys.executable, str(Path(__file__).with_name(name)), *args],
                          text=True, stdout=subprocess.PIPE)
    if proc.returncode != expected:
        raise SystemExit(f"{name} {args} exited {proc.returncode}, expected {expected}\n{proc.stdout}")
    return proc.stdout


for script, faults in [("double.py", 1), ("leaf.py", 3), ("verify_64_compute.py", 2), ("a5.py", 1)]:
    if "VIOLATION:" not in run(script, "--plant", expected=10):
        raise SystemExit(f"{script} failed to diagnose the planted fault")
    check = run(script, "--self-test")
    if check.count("VIOLATION:") != faults or not check.endswith("CONTROL_OK\n"):
        raise SystemExit(f"{script} failed controls\n{check}")
    print(f"{script} rejected {faults} planted fault(s), restored controls passed")
    out = run(script)
    if script == "leaf.py":
        report = json.loads(out)
        del report["cycles"]
        out = json.dumps(report, sort_keys=True)
    print(out.strip())
