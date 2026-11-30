#!/usr/bin/env python3
"""A cached run and a NOCACHE=1 run must accept and reject the same declarations.
开缓存与 NOCACHE=1 必须接受、拒绝相同的声明。

usage: tests/diffcache.py <kernel> [ndjson ...]
With no files, every tests/accept and tests/reject export is checked.
"""
import glob, os, shlex, subprocess, sys

def rows(stdout):
    out = []
    axioms = []
    phase = None
    for line in stdout.splitlines():
        if line == "axioms:":
            phase = "ax"
            continue
        if phase == "ax":
            if line.startswith("  "):
                axioms.append(line[2:])
                continue
            phase = None
        if line.startswith("OK    "):
            out.append(("OK", line[6:].strip()))
        elif line.startswith("FAIL  "):
            out.append(("FAIL", line[6:].split(":", 1)[0].strip()))
        elif line.startswith("-  "):
            out.append(("SKIP", line.strip()))
    return out, axioms

def run(kernel, path, nocache):
    env = os.environ.copy()
    env.pop("ONLY", None)
    if nocache:
        env["NOCACHE"] = "1"
    else:
        env.pop("NOCACHE", None)
    cmd = f"ulimit -s unlimited; exec {shlex.quote(kernel)} {shlex.quote(path)}"
    p = subprocess.run(["bash", "-lc", cmd], env=env, capture_output=True, text=True)
    return p.returncode, rows(p.stdout)

def main():
    kernel = sys.argv[1] if len(sys.argv) > 1 else "./kernel"
    files = sys.argv[2:]
    if not files:
        here = os.path.dirname(os.path.abspath(__file__))
        files = sorted(glob.glob(os.path.join(here, "accept", "*.ndjson"))
                       + glob.glob(os.path.join(here, "reject", "*.ndjson")))
    bad = 0
    for f in files:
        rc1, a = run(kernel, f, False)
        rc2, b = run(kernel, f, True)
        ok = rc1 == rc2 and a == b
        bad += not ok
        print(("ok   " if ok else "DIFF "), os.path.basename(f), "exit", rc1, rc2)
        if not ok:
            print("  cache  ", a)
            print("  nocache", b)
    print("failures:", bad)
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
