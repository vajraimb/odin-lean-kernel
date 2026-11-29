# odin-lean-kernel

A Lean 4 kernel type checker written in Odin. It reads one [lean4export](https://github.com/leanprover/lean4export) NDJSON file (format 3.1.0) and checks every declaration. It does not elaborate, compile, or run Lean source.

## Build

Tested with Odin `dev-2026-11-nightly:9a69916` (2026-11-03).

```
odin build kernel.odin -file -o:speed -out:kernel
```

## Run

```
ulimit -s unlimited
./kernel file.ndjson
```

Exit status: `0` if every declaration is accepted, `1` if any is rejected or skipped (a declaration kind this checker does not handle was not checked), `2` if the file cannot be read or the arguments are wrong. A second argument prints each declaration name as it is checked.

Before the summary, the checker prints every axiom the file admits, in order. For an export of one declaration and the declarations it depends on, that list is what the declaration trusts. `Quot` is a kernel primitive and is not an axiom.

```
axioms:
  propext
  Classical.choice
```

`NOCACHE=1` recomputes definitional equality, reduction and type inference instead of reusing a cached result. Substitution and lifting stay memoized. It is for testing: the accept and reject answers must match a normal run.

The checker uses a deep call stack, so `ulimit -s unlimited` is required.

## What has been checked

Exports are Lean 4.36.0, lean4export 3.1.0. Each line is one run of this build on one core (`taskset -c 0`) of a 4-core machine with a 15 GB memory limit, not a repeated benchmark.

| Input | Result | Wall | User | Max RSS |
| --- | --- | --- | --- | --- |
| Init, 58547 declarations | 58547 accepted, 0 rejected | 88.620 s | 85.070 s | 1753068 KB |
| Std, 96627 declarations | 96627 accepted, 0 rejected | 494.964 s | 483.292 s | 4408236 KB |
| Mathlib, 721845 declarations, 6.3 GB | 721845 accepted, 0 rejected | 6437.037 s | 6289.429 s | 12773972 KB |
| Lean Kernel Arena, 138 good and 92 bad files | 138/138 good accepted, 92/92 bad rejected | | | |

Init and Mathlib ran with nothing else on the machine. Std ran next to the Arena run, which used the other cores and a 400 s cap per file.

Against the previous build, Init was timed three times each, alternating, while another job held a different core: user time 89.78 s before (sd 0.89) and 94.47 s now (sd 2.16). Init is about 5% slower. Std and Mathlib have no such comparison; their figures are single samples.

The previous build did not finish Mathlib: it was killed at about 14.9 GB after 48867 accepts, inside `CommRingCat.instCreatesLimitRingCatForget₂RingHomCarrierCarrier`. On an export of that declaration and its 2247 dependencies, the previous build had not finished after 150 s; this build checks all of them in 4.2 s.

## Tests

```
python3 tests/run.py ./kernel
python3 tests/diffcache.py ./kernel
python3 tests/gen_cache_attacks.py --check
```

`tests/accept` holds exports that must be accepted and `tests/reject` exports that must be rejected. Each reject file ends in a false theorem, such as `Eq' T.b T.a` for a type `T` with two constructors, that a checker accepts only if it reuses an equality cached under other binders. `tests/diffcache.py` runs every file twice, once with `NOCACHE=1`, and requires the same declarations to be accepted and rejected. `tests/src` holds the Lean sources of the generated files; `tests/gen_cache_attacks.py` rebuilds the false theorems from the true exports. `tests/accept/with-axiom.ndjson` must report the axiom it admits. On Init, the first 43875 declarations matched a normal run with the result caches off, and none of them were rejected. `BitVec.flattenList.toNatAux.eq_3` had not finished after 30 minutes, so that run was stopped. The normal Init run is unaffected.

## Limits

- Universe levels are compared syntactically, except sorts, which use a conservative comparison. A term Lean's kernel accepts can be rejected here.
- The definitional-equality cache is lossy: an entry can be overwritten and the work done again.
- Every expression from the export stays in memory. The file itself is read a line at a time. Std peaked near 4.4 GB and Mathlib near 12.8 GB, so Mathlib needs a machine with more than that free.
- An export of a gigabyte or more gets its expression table reserved from the file size. `STORE_CAP=n` overrides the number of expressions reserved.
- Accepting a file means this checker derived every declaration. It is not a certified copy of Lean's kernel.

Licensed under Apache-2.0. See `LICENSE`.
