# odin-lean-kernel

[English](#english) · [中文](#zhongwen)

<a id="english"></a>

## English

A Lean 4 kernel type checker written in Odin. It reads one [lean4export](https://github.com/leanprover/lean4export) NDJSON file (format 3.1.0) and checks every declaration. It does not elaborate, compile, or run Lean source.

### Build

Tested with Odin `dev-2026-11-nightly:9a69916` (2026-11-03).

```
odin build kernel.odin -file -o:speed -out:kernel
```

### Run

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

### What has been checked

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

### Tests

```
python3 tests/run.py ./kernel
python3 tests/diffcache.py ./kernel
python3 tests/gen_cache_attacks.py --check
```

`tests/accept` holds exports that must be accepted and `tests/reject` exports that must be rejected. Each reject file ends in a false theorem, such as `Eq' T.b T.a` for a type `T` with two constructors, that a checker accepts only if it reuses an equality cached under other binders. `tests/diffcache.py` runs every file twice, once with `NOCACHE=1`, and requires the same declarations to be accepted and rejected. `tests/src` holds the Lean sources of the generated files; `tests/gen_cache_attacks.py` rebuilds the false theorems from the true exports. `tests/accept/with-axiom.ndjson` must report the axiom it admits. On Init, the first 43875 declarations matched a normal run with the result caches off, and none of them were rejected. `BitVec.flattenList.toNatAux.eq_3` had not finished after 30 minutes, so that run was stopped. The normal Init run is unaffected.

### Limits

- Universe levels are compared syntactically, except sorts, which use a conservative comparison. A term Lean's kernel accepts can be rejected here.
- The definitional-equality cache is lossy: an entry can be overwritten and the work done again.
- Every expression from the export stays in memory. The file itself is read a line at a time. Std peaked near 4.4 GB and Mathlib near 12.8 GB, so Mathlib needs a machine with more than that free.
- An export of a gigabyte or more gets its expression table reserved from the file size. `STORE_CAP=n` overrides the number of expressions reserved.
- Accepting a file means this checker derived every declaration. It is not a certified copy of Lean's kernel.

Licensed under Apache-2.0. The license text is English. See `LICENSE`.

<a id="zhongwen"></a>

## 中文

用 Odin 写的 Lean 4 内核类型检查器。它读一份 [lean4export](https://github.com/leanprover/lean4export) 的 NDJSON（格式 3.1.0），检查其中每一个声明。它不做阐述、不编译、也不运行 Lean 源文件。

### 构建

在 Odin `dev-2026-11-nightly:9a69916`（2026-11-03）上测过。

```
odin build kernel.odin -file -o:speed -out:kernel
```

### 运行

```
ulimit -s unlimited
./kernel file.ndjson
```

退出码：`0` 表示每个声明都被接受；`1` 表示有声明被拒绝或被跳过（出现了这个检查器不会检查的声明类型）；`2` 表示文件读不了，或参数不对。多给一个参数时，每开始检查一个声明就把它的名字打出来。

汇总之前，检查器按出现顺序列出这份文件所承认的全部公理。如果导出的是一个声明加上它所依赖的声明，这份清单就是该声明所信任的公理。`Quot` 是内核原语，不是公理。

```
axioms:
  propext
  Classical.choice
```

`NOCACHE=1` 重算定义等价、归约和类型推断，不复用缓存的结果。代入和提升仍然记忆化。这是给测试用的：接受和拒绝必须与正常运行一致。

检查器用得很深的调用栈，所以必须 `ulimit -s unlimited`。

### 查过什么

导出来自 Lean 4.36.0、lean4export 3.1.0。表里每一行是这个构建在一台 4 核、内存上限 15 GB 的机器上、绑在一个核（`taskset -c 0`）的一次运行，不是重复基准测试。

| 输入 | 结果 | 墙钟 | 用户时间 | 峰值 RSS |
| --- | --- | --- | --- | --- |
| Init，58547 个声明 | 58547 接受，0 拒绝 | 88.620 秒 | 85.070 秒 | 1753068 KB |
| Std，96627 个声明 | 96627 接受，0 拒绝 | 494.964 秒 | 483.292 秒 | 4408236 KB |
| Mathlib，721845 个声明，6.3 GB | 721845 接受，0 拒绝 | 6437.037 秒 | 6289.429 秒 | 12773972 KB |
| Lean Kernel Arena，138 个 good、92 个 bad | good 138/138 接受，bad 92/92 拒绝 | | | |

Init 和 Mathlib 运行时机器上没有别的任务。Std 是和 Arena 一起跑的，Arena 用了其他核，每个文件上限 400 秒。

相对上一个构建，Init 交替各测了三次，另一个核上还有任务：之前用户时间 89.78 秒（标准差 0.89），现在 94.47 秒（标准差 2.16）。Init 大约慢 5%。Std 和 Mathlib 没有这样的对照，表里的数字都是单次样本。

上一个构建没有跑完 Mathlib：接受了 48867 个之后，在 `CommRingCat.instCreatesLimitRingCatForget₂RingHomCarrierCarrier` 里、驻留大约 14.9 GB 时被杀掉。把该声明和它的 2247 个依赖单独导出，上一个构建 150 秒还没结束；这个构建 4.2 秒查完。

### 测试

```
python3 tests/run.py ./kernel
python3 tests/diffcache.py ./kernel
python3 tests/gen_cache_attacks.py --check
```

`tests/accept` 里的导出必须被接受，`tests/reject` 里的必须被拒绝。每个拒绝文件的结尾是一条假定理，例如两个构造子的类型 `T` 上的 `Eq' T.b T.a`。检查器只有在把别的绑定变量下缓存的等式拿来复用时，才会接受它。`tests/diffcache.py` 把每个文件跑两遍，其中一遍加 `NOCACHE=1`，要求接受和拒绝的声明相同。`tests/src` 是这些生成文件的 Lean 源码；`tests/gen_cache_attacks.py` 从真导出重建假定理。`tests/accept/with-axiom.ndjson` 必须把它所承认的那条公理的名字打出来。关掉结果缓存后，Init 的前 43875 个声明与正常运行一致，没有拒绝。`BitVec.flattenList.toNatAux.eq_3` 跑了 30 分钟没结束，于是停掉。正常的 Init 不受影响。

### 限制

- 宇宙层级按语法比较，排序（sort）除外，排序用的是保守比较。Lean 内核接受的项，这里可能被拒绝。
- 定义等价的缓存是有损的：一条记录可以被覆盖，工作得重做。
- 导出里的每个表达式都留在内存里。文件本身逐行读取。Std 峰值约 4.4 GB，Mathlib 约 12.8 GB，所以跑 Mathlib 的机器空闲内存要比这多。
- 1 GB 及以上的导出会按文件大小预留表达式表。`STORE_CAP=n` 改写预留的表达式个数。
- 接受一个文件，只说明这个检查器推出了每个声明。它不是 Lean 内核的经认证副本。

许可证是 Apache-2.0。许可证正文是英文。见 `LICENSE`。
