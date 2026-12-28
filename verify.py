"""Rebuild this distribution, then audit the imported Lean environment."""
import argparse
import hashlib
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Proofs"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean")
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--resume", action="store_true",
                    help="Use .build locally with the same installed dependencies only")
args = parser.parse_args()
if args.jobs < 1:
    raise SystemExit("--jobs must be positive")
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
checks = {}
for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
    sha, fn = line.split("  ", 1)
    if digest(ROOT / fn) != sha:
        raise SystemExit("Source digest mismatch: " + fn)
    checks[fn] = sha
mods = {p.stem: p for p in SRC.glob("*.lean")}
if {f for f in checks if f.startswith("Proofs/")} != {
        "Proofs/" + p.name for p in mods.values()}:
    raise SystemExit("Check source list")
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
if not re.search(r"version 4\.19\.0\b", version):
    raise SystemExit("Use Lean 4.19.0")
print(version, flush=True)
print("Build mode:", "local incremental" if args.resume else "clean")
print("Source integrity OK. Building", len(mods), "modules.", flush=True)
libs = [str(Path(s).resolve()) for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
deps = {}
for n, f in mods.items():
    s = f.read_text(encoding="utf8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", s):
        raise SystemExit("Review disallowed construct in " + f.name)
    deps[n] = set(re.findall(r"^import\s+(\w+)", s, re.M)) & mods.keys()

# Start long dependency chains early, irrespective of module spelling.
priority = dict.fromkeys(mods, 0)
for _ in mods:
    changed = False
    for n in mods:
        for m in deps[n]:
            if priority[m] <= priority[n]:
                priority[m] = priority[n] + 1
                changed = True
    if not changed:
        break
else:
    raise SystemExit("Cyclic dependency")

def build(obj):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj)] + libs))
    def run(path, extra):
        cmd = [args.lean, "-s", "65536", "-j1", "-DwarningAsError=true", *extra, path.name]
        ret = subprocess.run(cmd, cwd=path.parent, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        if ret.returncode:
            raise RuntimeError(f"{path.name}\n{ret.stdout}")
        return ret.stdout
    def one(n):
        target = obj / (n + ".olean")
        src = mods[n]
        stamp = obj / (n + ".sha")
        items = [version, digest(src)] + [ready[x] for x in sorted(deps[n])]
        key = hashlib.sha256("\n".join(items).encode()).hexdigest()
        if not (args.resume and target.is_file() and stamp.is_file()
                and stamp.read_text().strip() == key + " " + digest(target)):
            run(src, ["-o", str(target)])
            stamp.write_text(key + " " + digest(target), encoding="ascii")
        return key
    ready, running, todo = {}, {}, set(mods)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or running:
            for n in sorted(todo, key=lambda name: (-priority[name], name)):
                if len(running) >= args.jobs:
                    break
                if deps[n] <= ready.keys():
                    todo.remove(n)
                    running[pool.submit(one, n)] = n
            if not running:
                raise RuntimeError("Cyclic dependency")
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                n = running.pop(task)
                ready[n] = task.result()
                print("PASS", n, flush=True)
    print(run(ROOT / "Audit.lean", []))
    print("PASS project axiom audit")

if args.resume:
    obj = ROOT / ".build"
    obj.mkdir(exist_ok=True)
    build(obj)
else:
    with tempfile.TemporaryDirectory(prefix="shop-") as tmp:
        build(Path(tmp).resolve())
