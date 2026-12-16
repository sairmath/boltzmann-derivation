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
| Parallelism | `LEAN_NUM_THREADS=5` for the build (6 in its first two passes) |

The development on the project's main branch uses Lean v4.32.1. This branch
prunes it to the import closure of Theorem 1, renames deprecated API, converts
it to the module system and ports it to v4.35.0; the package-wide options of
the port are explained in [`COMPAT_OPTIONS.md`](COMPAT_OPTIONS.md). The
commit "Repair proofs for the full v4.35.0 build" holds the repairs made
during the build below: 233 files, 464 lines added and 423 removed. They are
proof repairs (renamed lemmas, tactics that now close a goal earlier,
explicit instances and implicit arguments, and term-mode proofs where the
kernel's recursion limit was hit), and every changed line lies in a proof
(including the proof fields of structure values), an import or an `open`
line, except the following, none of which changes the meaning of a
declaration:

- 18 theorem statements (23 lines removed, 21 added). In 15 of them,
  `Set.restrict`, now a deprecated alias, is written as `Set.domRestrict`
  (16 lines); in 2, a multi-line singleton `{…}` element is parenthesized
  (4 lines); and the private lemma `collapseCarrier_upperLift`
  (`Boltzmann/Molecule/ActualContactOInsertion.lean`) now states
  `collapseEdge source edges (edgeNames source (upperLift source edges edge)) = edge`
  instead of the equivalent `match` expression; the first step of its proof
  unfolds the new form to the old one.
- 4 definition bodies (5 lines): `Set.restrict` written as `Set.domRestrict`
  in `definition73FixedBottomResidualDiracMeasure`, a parenthesized
  singleton in `rootBranchEdges`, `Equiv.setCongr` replaced by
  `Set.equivOfEq` (the same equivalence) in `relabeledPreviousEquiv`, and an
  unused pattern variable renamed to `_` in
  `Section15GrowthExecutionPlan.actual`.

None of these declarations is copied into `Challenge.lean`, which holds the
compared statements and every definition they use, imports only Lean core and
Mathlib, and is what Comparator checks `Solution` against. The port adds no
`maxHeartbeats` or `maxRecDepth` option: the instance-search limits of
`COMPAT_OPTIONS.md` are the only limits it raises. The development's 116
`maxHeartbeats` and 9 `maxRecDepth` settings come unchanged from the main
branch: 105 and 5 of them apply to a single declaration (`set_option … in`),
the other 11 and 4 to the rest of their file or section. Four `simp` calls that ran
out of heartbeats were replaced by the lemma they needed.

## Build

`lake build` compiles the 7,474 modules of the development, the umbrella
module `Boltzmann` and `Solution` with `warningAsError = true`, and
`Challenge` with `warningAsError = false`, since its `sorry`s would otherwise be
errors: 7,477 modules in all. The build passes with no errors. Its
only warnings are deprecated Mathlib import paths (for example
`Mathlib.Data.Real.Basic`), and the two `sorry` warnings of `Challenge.lean`,
which states the compared theorems without proofs. It also prints
informational messages: the `#print axioms` results of 96 declarations in 25
modules (each one: `propext`, `Classical.choice`, `Quot.sound`) and two
`ring` suggestions to use `ring_nf`, where `ring` falls back to `ring_nf`
inside a proof that then succeeds.

The build was done incrementally during the port: 22 passes of `lake build`
with `LEAN_NUM_THREADS=5` (6 in the first two passes), each followed by
repairs of the modules that failed. The timed `lake build` commands of the
passes took 17,546 s of wall time in total (4.9 hours) and 70,848 s of CPU
time (31,199 s user and 39,649 s system, about 20 CPU-hours). The system time
is high on macOS; it is not representative of Linux.

### Estimate for Palomar's default profile

Palomar's default profile has 16 CPUs, 32 GiB of memory and a budget of
19,800 s. To estimate the build time on 16 CPUs, the per-module build times
from the pass logs (measured on this machine during the passes; 7,344 of the 7,477
modules, the others counted as 5 s) were scheduled over the import graph:

| Workers | Simulated build time |
|---|---|
| 5 | 14,801 s (4.1 hours; the passes took 17,546 s including failed attempts) |
| 8 | 9,268 s |
| 16 | 4,670 s (1.3 hours) |

The longest import chain takes 2,391 s, and the slowest single module 131 s.
On 16 workers of the speed of this machine the build should take about 1.3
hours; with workers twice as slow, about 2.6 hours. Adding the 939 s of the
local Comparator run below gives 5,609 s, or 10,279 s with workers twice as
slow, against the budget of 19,800 s.

This is a preliminary estimate with apparent headroom, not a measurement of
Palomar's run. Palomar's budget is shared by every stage of its run: setup,
the separate builds of the Challenge and the Solution, the exports, Comparator
with Lean's kernel, con-ron from the separately pinned checker release
v4.37.0-rc2 with 2 jobs, and NanoDa with 4 threads. con-ron may use at most
one hour and at most half of the remaining budget; if it cannot decide,
con-leche gets up to three hours, but a con-ron rejection is final. NanoDa
runs last with a 30-minute cap and 60 % of the memory; if it cannot check the
proof, Palomar records a warning, but if it rejects the proof, the
verification stops. Its runners are x86_64 Linux machines;
the local runs used an Apple M5 and the toolchain's bundled checkers, so their
times are only a rough guide. Not measured: the memory of 16 concurrent Lean
processes, and the Verso HTML render of the Challenge, which Palomar runs on a
separate 8-CPU, 16 GiB runner with limits of 8 MiB per rendered file and
25 MiB in total (rendering needs `bwrap`, which macOS lacks).
`Challenge.lean` has 972 lines and 47,602 bytes: within Palomar's limits of
1,000 lines and 100 KiB, but above the 300 lines and 32 KiB at which its
checks warn.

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

Result (16 December 2026, on the Lean files of this commit): the Challenge and
the Solution build, both are exported, and all three kernels accept the
Solution:

```
con-ron: accepted 130020 declarations (--verified)
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

With both builds up to date, the run took 989 s of wall time (1,032 s user and
114 s system CPU time); the largest process used at most 7.5 GB of resident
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
Among instances of equal priority, instance search tries those of later
imported modules first. `Mathlib.Analysis.Calculus.Deriv.Basic` imports
`Mathlib.Analysis.LocallyConvex.WithSeminorms` but not
`Mathlib.Topology.Algebra.Module.ModuleTopology`, which the later imports
brought in after it. The Challenge now imports `ModuleTopology` first and adds
`Mathlib.Analysis.LocallyConvex.AbsConvexOpen`; the reason is recorded next to
the import list in
[`challenge/assemble_challenge.py`](challenge/assemble_challenge.py), which
reproduces `Challenge.lean` exactly. With this order the next run passed, and
so did three later runs after changes to docstrings and comments, the last
of them the run above. Before each of these runs except the last, which
followed a change to the module comment only, the 266 constants
that `Challenge.lean` adds to the environment (its declarations and the
auxiliary declarations Lean generates for them: constructors, recursors,
equation lemmas and auxiliary proofs) were looked up by name in `Solution`:
all exist there, the hashes of all 266 types agree, and so do the hashes of
the values of the definitions among them. This pre-check did not compare the
values of theorems. Comparator compares every declaration it reaches in full,
except the proofs of the two compared theorems, which the Challenge leaves as
`sorry`.

Not run locally: Palomar's sandboxed run, its separately pinned con-ron or
con-leche release (the toolchain's bundled con-ron was used), and the Verso
render.
