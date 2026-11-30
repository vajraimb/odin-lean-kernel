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

### Representative proofs

On 2026-11-30 the same checker was run on single theorems from that Mathlib, each exported with the declarations its proof depends on. Every file was accepted, none were rejected or skipped, and none admitted `sorryAx`. Each file's axioms were `propext`, `Quot.sound` and `Classical.choice`, in some order. The wall times are one run each, measured around the process, not pinned to a core, and not a repeated benchmark. A larger closure takes longer because there is more to check.

| Theorem | Declarations | Wall |
| --- | --- | --- |
| Infinitude of primes, `Nat.exists_infinite_primes` | 2943 | 2.811 s |
| Fundamental theorem of arithmetic, `Nat.prod_primeFactorsList` and `Nat.primeFactorsList_unique` | 3287 | 2.802 s |
| Cantor's theorem, `Cardinal.cantor` | 3337 | 2.877 s |
| Irrationality of √2, `irrational_sqrt_two` | 10524 | 8.373 s |
| Wilson's theorem, `Nat.prime_iff_fac_equiv_neg_one` | 6673 | 5.121 s |
| Quadratic reciprocity, `legendreSym.quadratic_reciprocity` | 35360 | 65.773 s |
| Bertrand's postulate, `Nat.exists_prime_lt_and_le_two_mul` | 30346 | 53.621 s |
| Pythagorean theorem, `EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two` | 15919 | 12.054 s |
| Fermat's Last Theorem for n = 4, `fermatLastTheoremFour` | 7584 | 6.536 s |
| Intermediate value theorem, `intermediate_value_Icc` | 2885 | 2.135 s |
| Fundamental theorem of algebra, `Complex.exists_root` | 46210 | 82.176 s |
| Fermat's Last Theorem for n = 3, `fermatLastTheoremThree` | 66956 | 200.221 s |

`fermatLastTheoremFour` and `fermatLastTheoremThree` are the cases Mathlib has, not the full theorem. The Pythagorean line is the Euclidean form: the angle at the middle point is a right angle exactly when the squares of the distances add. `Complex.exists_root` says a nonconstant complex polynomial has a root.

On 2026-12-01 the same checker ran a second set, measured the same way. Every file was accepted, with nothing rejected, skipped, or depending on `sorryAx`. Bézout's lemma and the Chinese remainder theorem admit only `propext` and `Quot.sound`. Every other file in this set also admits `Classical.choice`.

| Theorem | Declarations | Wall |
| --- | --- | --- |
| Bézout's lemma, `Int.gcd_eq_gcd_ab` | 1013 | 1.602 s |
| Chinese remainder theorem, `Nat.modEq_and_modEq_iff_modEq_mul` | 1078 | 1.141 s |
| Schröder–Bernstein, `Function.Embedding.schroeder_bernstein` | 1419 | 1.245 s |
| Lagrange's theorem, `Subgroup.card_subgroup_dvd_card` | 5324 | 3.303 s |
| Fermat's little theorem, `ZMod.pow_card_sub_one_eq_one` | 8060 | 4.699 s |
| Lagrange's four-square theorem, `Nat.sum_four_squares` | 12611 | 10.018 s |
| Sylow's first theorem, `Sylow.exists_subgroup_card_pow_prime` | 12404 | 8.548 s |
| A Liouville number is transcendental, `transcendental_liouvilleNumber` | 20697 | 18.904 s |
| The reals are uncountable, `Cardinal.not_countable_real` | 15740 | 10.441 s |
| Basel problem, `hasSum_zeta_two` | 41696 | 54.795 s |
| Mean value theorem, `exists_hasDerivAt_eq_slope` | 16229 | 14.055 s |
| Cauchy–Schwarz, `inner_mul_inner_self_le` | 12683 | 8.702 s |
| Irrationality of π, `irrational_pi` | 40634 | 57.962 s |
| Fundamental theorem of calculus, `intervalIntegral.integral_eq_sub_of_hasDerivAt` | 35833 | 38.587 s |
| Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_modEq` | 66030 | 135.343 s |

`Sylow.exists_subgroup_card_pow_prime` is the form "if `p ^ n` divides the order of a finite group, the group has a subgroup of that order." Dirichlet's line is infinitely many primes in a coprime residue class. The Basel line is `∑ 1/n² = π²/6`. The Liouville line is one family of transcendental reals, not a claim that π is transcendental. The calculus line is `∫_a^b f' = f b - f a`.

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

### 有代表性的证明

2026-11-30，用同一个检查器查了这份 Mathlib 里的单条定理。每份导出是该定理加上证明所依赖的声明。每份文件都被接受，没有拒绝，没有跳过，也没有承认 `sorryAx`。每份文件的公理都是 `propext`、`Quot.sound` 和 `Classical.choice`，次序不一。墙钟是各跑一次、包住进程测的，没有绑核，也不是重复基准。闭包越大，要查的声明越多，时间就越长。

| 定理 | 声明数 | 墙钟 |
| --- | --- | --- |
| 素数无穷，`Nat.exists_infinite_primes` | 2943 | 2.811 秒 |
| 算术基本定理，`Nat.prod_primeFactorsList` 与 `Nat.primeFactorsList_unique` | 3287 | 2.802 秒 |
| 康托尔定理，`Cardinal.cantor` | 3337 | 2.877 秒 |
| √2 无理，`irrational_sqrt_two` | 10524 | 8.373 秒 |
| 威尔逊定理，`Nat.prime_iff_fac_equiv_neg_one` | 6673 | 5.121 秒 |
| 二次互反律，`legendreSym.quadratic_reciprocity` | 35360 | 65.773 秒 |
| 伯特兰公设，`Nat.exists_prime_lt_and_le_two_mul` | 30346 | 53.621 秒 |
| 勾股定理，`EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two` | 15919 | 12.054 秒 |
| 费马大定理 n = 4，`fermatLastTheoremFour` | 7584 | 6.536 秒 |
| 介值定理，`intermediate_value_Icc` | 2885 | 2.135 秒 |
| 代数基本定理，`Complex.exists_root` | 46210 | 82.176 秒 |
| 费马大定理 n = 3，`fermatLastTheoremThree` | 66956 | 200.221 秒 |

`fermatLastTheoremFour` 和 `fermatLastTheoremThree` 是 Mathlib 里已有的情形，不是完整的费马大定理。勾股那条是欧氏空间里的形式：中间点的夹角为直角，当且仅当两段距离的平方相加。`Complex.exists_root` 说的是非常数复多项式有根。

2026-12-01，同一个检查器又查了一批，测法相同。每份文件都被接受，没有拒绝，没有跳过，也不依赖 `sorryAx`。贝祖引理和中国剩余定理只承认 `propext` 和 `Quot.sound`。这一批里的其他文件还承认 `Classical.choice`。

| 定理 | 声明数 | 墙钟 |
| --- | --- | --- |
| 贝祖引理，`Int.gcd_eq_gcd_ab` | 1013 | 1.602 秒 |
| 中国剩余定理，`Nat.modEq_and_modEq_iff_modEq_mul` | 1078 | 1.141 秒 |
| 施罗德–伯恩斯坦定理，`Function.Embedding.schroeder_bernstein` | 1419 | 1.245 秒 |
| 拉格朗日定理，`Subgroup.card_subgroup_dvd_card` | 5324 | 3.303 秒 |
| 费马小定理，`ZMod.pow_card_sub_one_eq_one` | 8060 | 4.699 秒 |
| 拉格朗日四平方定理，`Nat.sum_four_squares` | 12611 | 10.018 秒 |
| 西罗第一定理，`Sylow.exists_subgroup_card_pow_prime` | 12404 | 8.548 秒 |
| 刘维尔数超越，`transcendental_liouvilleNumber` | 20697 | 18.904 秒 |
| 实数不可数，`Cardinal.not_countable_real` | 15740 | 10.441 秒 |
| 巴塞尔问题，`hasSum_zeta_two` | 41696 | 54.795 秒 |
| 中值定理，`exists_hasDerivAt_eq_slope` | 16229 | 14.055 秒 |
| 柯西–施瓦茨不等式，`inner_mul_inner_self_le` | 12683 | 8.702 秒 |
| π 无理，`irrational_pi` | 40634 | 57.962 秒 |
| 微积分基本定理，`intervalIntegral.integral_eq_sub_of_hasDerivAt` | 35833 | 38.587 秒 |
| 狄利克雷定理，`Nat.forall_exists_prime_gt_and_modEq` | 66030 | 135.343 秒 |

`Sylow.exists_subgroup_card_pow_prime` 的内容是：若 `p ^ n` 整除有限群的阶，则存在这个阶的子群。狄利克雷那条是与模互素的剩余类里有无穷多个素数。巴塞尔那条是 `∑ 1/n² = π²/6`。刘维尔那条是一族超越实数，不是「π 超越」。微积分那条是 `∫_a^b f' = f b - f a`。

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
