"""Check the tracked release inventory and screen Lean sources before the build."""
import json
from pathlib import Path
import re
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


if sys.argv[1:] == ["--pins"]:
    for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        root = Path(".lake/packages") / package["name"]
        if git("-C", root, "rev-parse", "HEAD").strip() != package["rev"]:
            raise SystemExit(f"unexpected revision for {root}")
        if git("-C", root, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit(f"modified dependency {root}")
    print("Dependency revisions match the manifest")
    sys.exit()

tracked = set(git("ls-files", "-z").split("\0")) - {""}
listed = {line.split("  ", 1)[1] for line in Path("SHA256SUMS").read_text().splitlines()}
if tracked != listed | {"SHA256SUMS"}:
    raise SystemExit("checksum inventory does not match the Git index")
lean = {name for name in tracked if name.endswith(".lean")}
if lean != {name + ".lean" for name in sys.argv[1:]}:
    raise SystemExit("unaccounted Lean file")
banned = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b")
private = re.compile(r"(?i)(?:/(?:users|home)/[^/\s]+/|file:/{3}|-----BEGIN [A-Z ]*PRIVATE KEY-----)")
for name in sorted(tracked):
    path = Path(name)
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"expected regular file {name}")
    data = path.read_text()
    if private.search(name + "\n" + data):
        raise SystemExit(f"possible private material in {name}")
    if name in lean and banned.search(data):
        raise SystemExit(f"forbidden Lean construct in {name}")
print("Release inventory and source checks passed")
