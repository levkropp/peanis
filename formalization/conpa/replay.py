#!/usr/bin/env python3
"""Replay the stock Lean Gödel-II audit, optionally rebuilding all local modules."""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding='utf-8')

COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
FOUNDATION = "89dd1fd6292803770184e2ba6c4dc6af65bcbef9"
ROOT = "PeanisBridge.TraceGodelII"
EXPECTED = {
    "canonicalBotTrace", "boundedConCanonical", "weakBaseConsistencyImplication",
    "peanisConPAUnprovableWithConsistency", "peanisConPAUnprovable",
}
BASE = pathlib.Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("foundation", type=pathlib.Path)
modes = parser.add_mutually_exclusive_group()
modes.add_argument("--rebuild", action="store_true", help="rebuild the source-only dependency graph")
modes.add_argument("--reuse-rebuilt", action="store_true", help="audit an already completed source rebuild")
opts = parser.parse_args()
foundation = opts.foundation.resolve()
source = BASE / "bridge-src"
compiled = BASE / ("bridge-rebuilt" if (opts.rebuild or opts.reuse_rebuilt) else "bridge-compiled")
lean = ["lean", "+leanprover/lean4:v4.37.1", "-j4", "-M4096"]
version = subprocess.check_output(lean + ["--version"], text=True).strip()
if COMMIT not in version:
    raise RuntimeError(f"Wrong Lean compiler {version}")
head = subprocess.check_output(["git", "-C", str(foundation), "rev-parse", "HEAD"], text=True).strip()
if head != FOUNDATION:
    raise RuntimeError(f"Wrong Foundation pin {head}")
pin_manifest = BASE / "pins/lake-manifest.json"
if not pin_manifest.exists():
    pin_manifest = foundation / "lake-manifest.json"
packages = json.loads(pin_manifest.read_text(encoding="utf-8-sig"))["packages"]
if len(packages) != 14:
    raise RuntimeError("Unexpected dependency pin count")
for dep in packages:
    name = dep["name"].strip("«»")
    checkout = foundation / ".lake/packages" / name
    actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if actual != dep["rev"]:
        raise RuntimeError(f"Wrong pinned dependency {name}: {actual}")
bundle_manifest = BASE / "manifest.json"
if bundle_manifest.exists():
    d = json.loads(bundle_manifest.read_text(encoding="utf-8-sig"))
    for name, digest in d["files"].items():
        f = BASE / pathlib.Path(name)
        if hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Bundle byte mismatch: {name}")
paths = [compiled, foundation / ".lake/build/lib/lean"]
paths.extend(p / ".lake/build/lib/lean" for p in (foundation / ".lake/packages").iterdir() if p.is_dir())
env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(p) for p in paths if p.is_dir() or p == compiled),
       "LEAN_NUM_THREADS": "4"}
# Follow source dependencies, rejecting any missing local module rather than
# accidentally resolving it from another project on the system.
ordered = []
seen = set()
active = set()
def descend(module):
    if not module.startswith(("Peanis.", "PeanisBridge.")):
        return
    if module in seen:
        return
    if module in active:
        raise RuntimeError(f"Cycle at {module}")
    active.add(module)
    rel = pathlib.Path(*module.split("."))
    f = source / rel.with_suffix(".lean")
    if not f.is_file():
        raise FileNotFoundError(f"Missing local source module {module}")
    for line in f.read_text(encoding="utf-8-sig").splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+(\S+)", line)
        if m:
            descend(m[1])
    active.remove(module)
    seen.add(module)
    ordered.append((module, f, rel))
descend(ROOT)
if len(ordered) != 138:
    raise RuntimeError(f"Unexpected local import graph size {len(ordered)}")
if opts.rebuild:
    compiled.mkdir(exist_ok=True)
    for module, f, rel in ordered:
        out = compiled / rel.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        print(f"Rebuilding {module}", flush=True)
        subprocess.run(lean + ["-R", str(source), "-o", str(out), str(f)], env=env, check=True)
else:
    for module, _, rel in ordered:
        if not (compiled / rel.with_suffix(".olean")).is_file():
            raise FileNotFoundError(f"Missing compiled local module {module}")
audit = BASE / "evidence/audits/C88Audit.lean"
if not audit.exists():
    audit = BASE / "C88Audit.lean"
completed = subprocess.run(lean + [str(audit)], env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="strict")
print(completed.stdout)
completed.check_returncode()
matches = re.findall(r"'PeanisBridge\.TraceGodelII\.(\w+)' depends on axioms: \[([^\]]+)\]", completed.stdout, flags=re.S)
if {n for n, _ in matches} != EXPECTED:
    raise RuntimeError("Final named theorem audit incomplete")
if any(set(re.split(r",\s*", ax.strip())) != {"propext", "Classical.choice", "Quot.sound"}
       for _, ax in matches):
    raise RuntimeError("Unexpected axiom dependencies")
print("PASS: all five final theorem audits have only the three standard Lean host axioms.")

