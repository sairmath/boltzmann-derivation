# Local verification record

This file records the local checks run on this commit before submission. None
of them is Palomar's own verification, which runs on Linux in a sandbox with
its own builds, exports and separately pinned checkers.

## Setup

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` ([`lean-toolchain`](../../lean-toolchain)) |
| Mathlib | `v4.35.0` ([`lake-manifest.json`](../../lake-manifest.json)), prebuilt with `lake exe cache get` |
| Machine | Apple M5, 10 cores, 24 GB memory, macOS 26.2 |
| Parallel jobs | 5 Lean processes for the build |

The development on the project's main branch uses Lean v4.32.1. This branch
prunes it to the import closure of Theorem 1, renames deprecated API, converts
it to the module system and ports it to v4.35.0; the package-wide options of
the port are explained in [`COMPAT_OPTIONS.md`](COMPAT_OPTIONS.md). The
commit "Repair proofs for the full v4.35.0 build" holds the proof repairs made
during the build below (233 files): renamed
lemmas, tactics that now close a goal earlier, explicit instances and implicit
arguments, and term-mode proofs where the kernel's recursion limit was hit.
In that commit every changed line lies in a proof (including the proof
fields of structure values), an import or an `open` line, except 18 lines
inside statements, which do not change their meaning: `Set.restrict`, now a
deprecated alias, is written as `Set.domRestrict`, and in two statements a
multi-line singleton `{…}` element is parenthesized. The compared statements themselves are in `Challenge.lean`,
which imports only Mathlib, and Comparator checks `Solution` against them.
No `maxHeartbeats` option was added anywhere (the instance-search limits of
`COMPAT_OPTIONS.md` are the only raised limits); four `simp` calls that ran out
of heartbeats were replaced by the lemma they needed.

## Build

`lake build` compiles the 7,474 modules of the development, `Challenge` and
`Solution`, with `warningAsError = true`. The build passes with no errors. Its
only warnings are deprecated Mathlib import paths (for example
`Mathlib.Data.Real.Basic`), and the two `sorry` warnings of `Challenge.lean`,
which states the compared theorems without proofs. It also prints
informational messages: the `#print axioms` results of 96 lemmas in 25
modules (each one: `propext`, `Classical.choice`, `Quot.sound`) and two
`ring` suggestions to use `ring_nf`, where `ring` falls back to `ring_nf`
inside a proof that then succeeds.

The build was done incrementally during the port: 22 passes of
`lake build -j 5`, each followed by repairs of the modules that failed. The
passes took 17,546 s of wall time in total (4.9 hours) and 70,848 s of CPU
time (31,199 s user and 39,649 s system, about 20 CPU-hours). The system time
is high on macOS; it is not representative of Linux.

### Estimate for Palomar's default profile

Palomar's default profile has 16 CPUs, 32 GiB of memory and a budget of
19,800 s. To estimate the build time on 16 CPUs, the per-module build times
from the pass logs (measured with 5 jobs on this machine; 7,344 of the 7,477
modules, the others counted as 5 s) were scheduled over the import graph:

| Workers | Simulated build time |
|---|---|
| 5 | 14,801 s (4.1 hours; the passes took 17,546 s including failed attempts) |
| 8 | 9,268 s |
| 16 | 4,670 s (1.3 hours) |

The longest import chain takes 2,391 s, and the slowest single module 131 s.
On 16 workers of the speed of this machine the build should take about 1.3
hours; with workers twice as slow, about 2.6 hours. Together with the
Comparator run below, this is within the 19,800 s budget. Not measured: the
memory of 16 concurrent Lean processes, and the Verso HTML render (it needs
`bwrap`, which macOS lacks).

## Axioms

```lean
import Solution
#print axioms Boltzmann.Main.theoremOneClassicalExplicitRate
#print axioms Boltzmann.Main.theoremOneClassicalWithGlobalRegularity
```

Both theorems depend on `[propext, Classical.choice, Quot.sound]` only, the
three axioms that [`comparator.json`](../../comparator.json) permits.

## Comparator

[`scripts/verify-comparator.sh`](../../scripts/verify-comparator.sh) needs
`bwrap`, which macOS lacks. The same check was run directly, with the config
that the script generates (the submitted `comparator.json` plus the
toolchain's bundled NanoDa and con-ron as external kernels) and without the
sandbox:

```sh
lake comparator --config <generated config> --inadvisably-no-sandbox
```

Result (third run, 15 December 2026): the Challenge and the Solution build,
both are exported, and all three kernels accept the Solution:

```
con-ron: accepted 130020 declarations (--verified)
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

With both builds up to date, the run took 948 s of wall time (1,056 s user and
107 s system CPU time); the largest process used at most 10.2 GB of resident
memory.

The first two runs stopped before the kernels with "Const does not match
between challenge and target", first at an auxiliary proof of
`OriginalFreeFlightAt`, then at the structure `IntervalClassicalBoltzmannSolution`.
In both cases the Challenge text was identical to the development, but with
its smaller set of Mathlib imports, instance search found different instances
for the same statement: `ContinuousSMul ℝ ℝ` (used by `HasDerivWithinAt`) as
`IsModuleTopology.toContinuousSMul` instead of
`PolynormableSpace.continuousSMul`, and the `PolynormableSpace` instance on
`Position d` through `IsNormableSpace` instead of `LocallyConvexSpace`.
Instance search tries instances of equal priority from the most recently
imported module first, so the Challenge now imports
`Mathlib.Topology.Algebra.Module.ModuleTopology` first and adds
`Mathlib.Analysis.LocallyConvex.AbsConvexOpen`; the reason is recorded next to
the import list in
[`challenge/assemble_challenge.py`](challenge/assemble_challenge.py), which
reproduces `Challenge.lean` exactly. Before the third run, the type and value
of each of the 266 constants that `Challenge.lean` declares were compared by
hash with the same constants in `Solution`: all agree.

Not run locally: Palomar's sandboxed run, its separately pinned con-ron or
con-leche release (the toolchain's bundled con-ron was used), and the Verso
render.
