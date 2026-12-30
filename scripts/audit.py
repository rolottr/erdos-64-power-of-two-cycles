"""Enumerate public constants in each compiled module and audit their dependencies."""
from pathlib import Path
import re
import subprocess
import sys


def lean(file):
    proc = subprocess.run(["lake", "env", "lean", file], text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        raise SystemExit(proc.returncode)
    return proc.stdout


tmp = Path(sys.argv[1])
modules = sys.argv[2:]
imports = "".join(f"import {m}\n" for m in modules)
inventory = tmp / "Inventory.lean"
inventory.write_text("import Lean\n" + imports + """
open Lean
run_cmd do
  let env ← getEnv
  let targets : List Name := [""" + ", ".join("`" + m for m in modules) + """]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      for c in data.constants do
        if !isPrivateName c.name && !c.name.isInternal then
          IO.println s!"{mod} {c.name}"
""")
names = set()
seen_modules = set()
for line in lean(inventory).splitlines():
    module, name = line.split()
    if module not in modules or name in names:
        raise SystemExit(f"unexpected inventory line {line}")
    names.add(name)
    seen_modules.add(module)
if seen_modules != set(modules):
    raise SystemExit("incomplete module inventory")

audit = tmp / "Audit.lean"
audit.write_text(imports + "set_option linter.auxLemma false\n" +
                 "".join(f"#print axioms {n}\n" for n in sorted(names)))
output = lean(audit)
print(output, end="")
allowed = {"propext", "Classical.choice", "Quot.sound"}
checked = set()
for line in output.splitlines():
    match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if not match:
        raise SystemExit(f"unrecognized audit output {line}")
    name, dependencies = match.groups()
    if name not in names or name in checked:
        raise SystemExit(f"unexpected declaration {name}")
    if dependencies and set(dependencies.split(", ")) - allowed:
        raise SystemExit(f"nonstandard dependency in {line}")
    checked.add(name)
if checked != names:
    raise SystemExit(f"missing audit output for {names - checked}")
print(f"Audited {len(checked)} public declarations in {len(modules)} modules")
