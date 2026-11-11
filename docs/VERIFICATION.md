# Verification

This page records what has been checked about Theorem 1, and how to check it
again.

## The theorem

[Boltzmann.Main.theoremOneClassicalExplicitRate](../Boltzmann/Main/TheoremOneClassicalHolds.lean#L47)
proves the statement
[Boltzmann.Main.TheoremOneClassicalExplicitRateStatement](../Boltzmann/Main/TheoremOneClassicalStatement.lean#L76)
for every `d` (the statement itself asks $2 \le d$).
[Boltzmann.Main.theoremOneClassicalWithGlobalRegularity](../Boltzmann/Main/TheoremOneClassicalHolds.lean#L57)
adds the existence of the hard-sphere flow.

| Check | Result |
|---|---|
| Axioms of the three theorems of [`TheoremOneClassicalHolds.lean`](../Boltzmann/Main/TheoremOneClassicalHolds.lean) | exactly `propext`, `Classical.choice`, `Quot.sound` |
| Independent restatement | [`Verify.lean`](../Verify.lean) restates the complete unfolded conclusion, with every quantifier and the explicit rate, proves it by the theorem alone, and derives the bound on the ordinary integral of the absolute difference |
| No external input | the flow input of the statement is constructed: [Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput](../Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87) |
| Build fidelity | every module of the import closure of the theorem (7,474 modules) is served by an object compiled from its current source, against objects of the current sources of its imports, with warnings as errors |
| Constant closure | the theorem with the flow depends on 131,552 constants, 64,719 of them in this library; every node of the [blueprint](../BLUEPRINT.md) is among them |
| Trust scan | no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial` or `implemented_by` in the library |
| Statement | [`TheoremOneClassicalStatement.lean`](../Boltzmann/Main/TheoremOneClassicalStatement.lean) is unchanged since 2026-09-12; the norm (1.15) that it uses received the authors' radius correction on 2026-09-27 |

Theorem 1 was proved on 2026-10-06 (`fa4297b23`); Proposition 6.2 as a
standalone statement and (3.20) in the form of its proof followed the same day
(`111ae868d`). The Lean sources have not changed since.

## The whole library

The library has 10,419 modules. The 2,945 outside the import closure of the
theorem ([DESIGN](DESIGN.md), Section 3) are checked as well:

| Check | Result |
|---|---|
| Compilation | each of the 10,419 modules, and the [umbrella `Boltzmann.lean`](../Boltzmann.lean), is served by an object compiled from its current source, against objects of the current sources of its imports, with warnings as errors |
| Declarations | the library declares 149,654 constants, 102,431 of them theorems, and no axiom |
| Axioms | the axioms reachable from all 149,654 constants are exactly `propext`, `Classical.choice`, `Quot.sound` |
| Tracked axiom audit | each of the 56,070 declarations of [`scripts/AxiomAudit.lean`](../scripts/AxiomAudit.lean) exists |
| Declaration registry | each of the 58,124 names of [`blueprint/lean_decls`](../blueprint/lean_decls) exists |

For 1,066 of the 2,945 modules outside the closure, no object on hand could be
traced to the current sources: the Lake build they came from predates later
changes to the library (the repair of Definition 9.4 on 2026-10-03 among
them), and the rebuild of October 2026 covered the modules on the route to the
theorem. These 1,066 modules were compiled on 2026-11-11 from the unchanged
sources: all of them compile. The 90 `#print axioms` commands in their sources
report the three axioms above.

## Current check

Run on 2026-11-11. The Lean sources are those of commit `4dbb4d966`, unchanged
since `111ae868d`; the compilation steps ran in a fresh clone of that commit.

| Step | Result |
|---|---|
| `bash scripts/verify.sh --source-only`: umbrella imports, trust scan, import layers, English-only documentation, links | pass |
| Tracing of the 10,420 objects (10,419 modules and the umbrella) to the current sources | 0 left to rebuild after the 1,066 modules above and the umbrella were compiled; no source differs from the commit |
| [`Verify.lean`](../Verify.lean) | elaborates; the three theorems report the three axioms |
| Axioms reachable from every constant of the library, from the tracked audit list and from the registry | the three axioms in each case |

The objects come from 7,187 modules built by Lake in a working copy, 2,166
compiled module by module in October 2026 (1,527 in the rebuild that followed
the repair of Definition 9.4 and 639 in the nine batches published after it)
and 1,067 compiled for this check. The tracing and the module-by-module
compilation use the maintainers' incremental build tooling, which is not part
of this repository; it runs `lean` with the options of the `lakefile.toml`.

Not run: `lake build` itself, and therefore the gate steps that call Lake
(`scripts/check_axioms.py`, `scripts/check_decls.py`). Their content was
checked instead by one traversal of the dependency graph of the compiled
library: the existence of every listed name and the set of axioms reachable
from them.

## Reproducing the checks

```sh
lake exe cache get
lake build                             # every module (long)
bash scripts/verify.sh                 # the complete gate
bash scripts/verify.sh --source-only   # only the checks that need no build
lake env lean Verify.lean              # statement and axioms of Theorem 1
```

[BUILDING](BUILDING.md) describes the build and how the checked objects were
produced. A single cold `lake build` of the final commit has not been run; it
is the remaining independent check.
