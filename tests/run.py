#!/usr/bin/env python3
"""Regression exports for the kernel. 内核的回归导出。

tests/accept/*.ndjson must exit 0, tests/reject/*.ndjson must exit 1.
Every file must print the axiom list below. ONLY= is ignored: a run with it
set still checks every declaration.

Each reject file ends with a false theorem that a kernel accepts only if it
reuses an equality cached under other binders. The accept file of the same
name is the Lean export it was edited from. tests/gen_cache_attacks.py
rebuilds the generated ones.

An accept file without a reject twin is a Lean export this kernel once
rejected, or a file whose axiom list is part of the test.
quot-lift-held-in-field has `Quot.lift f h` stored in a structure field.
with-axiom admits one axiom and must name it.

usage: tests/run.py <kernel>
"""
import glob, os, shlex, subprocess, sys

kernel = sys.argv[1] if len(sys.argv) > 1 else "./kernel"
here = os.path.dirname(os.path.abspath(__file__))

# Files whose accepted axioms are not empty.
AXIOMS = {
    "with-axiom.ndjson": ["trustedMarker"],
    "unsupported-declaration.ndjson": ["trustedMarker"],
    # Quot.sound is an axiom of Lean's prelude; the quotient sample depends on it.
    "quot-lift-held-in-field.ndjson": ["Quot.sound"],
}

def axiom_list(stdout):
    lines = stdout.splitlines()
    try:
        i = lines.index("axioms:")
    except ValueError:
        return None
    out = []
    for line in lines[i + 1:]:
        if not line.startswith("  "):
            break
        out.append(line[2:])
    return out

bad = 0
env = os.environ.copy()
env.pop("ONLY", None)
env.pop("NOCACHE", None)
for want, sub in ((0, "accept"), (1, "reject")):
    for f in sorted(glob.glob(os.path.join(here, sub, "*.ndjson"))):
        cmd = f"ulimit -s unlimited; exec {shlex.quote(kernel)} {shlex.quote(f)}"
        p = subprocess.run(["bash", "-lc", cmd], env=env, capture_output=True, text=True)
        name = os.path.basename(f)
        axioms = axiom_list(p.stdout)
        ok = p.returncode == want and axioms == AXIOMS.get(name, [])
        bad += not ok
        print(("ok   " if ok else "WRONG"), sub, name, "exit", p.returncode, "axioms", axioms)

# ONLY= must not skip checking.
sample = os.path.join(here, "accept", "with-axiom.ndjson")
env["ONLY"] = "this-name-is-not-a-declaration"
cmd = f"ulimit -s unlimited; exec {shlex.quote(kernel)} {shlex.quote(sample)}"
p = subprocess.run(["bash", "-lc", cmd], env=env, capture_output=True, text=True)
ok = p.returncode == 0 and axiom_list(p.stdout) == ["trustedMarker"]
bad += not ok
print(("ok   " if ok else "WRONG"), "ONLY is ignored", "exit", p.returncode)

print("failures:", bad)
sys.exit(1 if bad else 0)
