# C882: actual regular-source thin-layer consumer

## Paper step and exact scope

Locked arXiv:2408.07818v3 SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`,
Lemma12.7, Definition12.8 and Proposition12.9 proof Parts2--3, printed137--138.

The actual original-full-regular-F consumer now constructs one SAME target,
one legal O-deletion prefix and a thin index on its ACTUAL temporal cut.
It retains the original physical labels, fullness, auxiliary forest and
original deletion-count bound. The atom fibers form a bounded disjoint
cover, every fiber is a forest, each positive fiber has atom-bond component
count at most the ORIGINAL physical-layer recollision number, and actual
parents never point to a larger thin index. Zero is equivalent to having
no positive exact cluster in the SAME current physical-layer owner fiber.

This is the actual single-layer atom-fiber application of P12.9(3), the
forest part of (4), and the within-layer order used in (5). It is not
the original zero-component count, multilayer lexicographic assembly,
exception bounds, full P12.9, P12.18, Chapter12 or Theorem1 closure.
Atom-free complete components remain in the actual target; the stated
atom-bond component count does not silently count them as atoms.
Chapter12 remains ACTIVE; necessary13 serves12, then whole13/14/15 in order.

## Actual declarations and dependency removal

The first two rows below use namespace
`Boltzmann.Molecule.MoleculeData.WellFormed`; the others use
`Boltzmann.HardSphere`. Explicit public declarations are registered exactly
once; private helpers are excluded.

| Producer | Original hypotheses and proved effect | Actual consumer |
| --- | --- | --- |
| `lemma127IsConnectedIn_moleculeComponentAtoms`, `component_treeSplitting` in [actual component splitting](../Boltzmann/Molecule/ActualComponentTreeSplitting.lean) | General well-formed mixed C/O data. Canonical singleton restriction proves actual component connectivity, including empty-atom cases; the existing complete Lemma12.7 applies to its literal rank. | Actual atom-owner bridge and same-component splitting. |
| `def128CompOf_univ_eq_moleculeComponentAtoms`, `def128_componentRank_le_of_componentCap` in [actual owner](../Boltzmann/Molecule/ActualThinComponentOwner.lean) | Literal whole-atom bond component equals the actual complete component's atom set. A proved complete-component cap supplies the exact thin-index rank input. No global no-empty premise. | Thin assignment consumes C881's produced component cap. |
| `layerCut_recollisionNumber_univ_le_original_of_actualRefiningPrefix` in [original total budget](../Boltzmann/Estimates/ActualCutTotalRankBudget.lean) | Original auxiliary forest propagates through the SAME actual prefix. Actual cut whole rank equals the complete cluster sum, reindexed to the SAME original layer sum and bounded by original R. | Positive thin-fiber component count. |
| `layerCut_component_isCyclic_iff_positive_exactCluster` in [exact cyclic criterion](../Boltzmann/Estimates/ActualCutCyclicClusterCriterion.lean) | Actual componentwise rank identity plus nonnegative cluster ranks gives the precise positive-owner-fiber iff. No termwise inference from a whole aggregate. | Exact zero assignment, replacing an unproved predicate identification. |
| `exists_actualRegularThinLayerAssignment` in [actual application](../Boltzmann/Estimates/ActualRegularThinLayerConsumer.lean) | ORIGINAL exact-F member, honest original fullness and physical layer. Constructs target/prefix/index and all stated forest, cover, count, label and order conclusions. No successful-run or result record input. | Next actual zero-component preservation and later P12.9 consumers. |

The application calls C881's
`exists_actualRefinedLayer_componentRecollision_le_of_exactF` exactly once.
The existing pure `def128ThinIndex`/`def128ThinSet` lemmas apply on the
CURRENT cut incidence with `T = univ`; replacement bonds are already part
of that incidence. The old ambient deletion process, `def128Reaches` and
`LayerData.Refinement` are not used.

The positive count chain is the proved thin count <= current cyclic
component count <= current whole-cut rank <= ORIGINAL R. The index bound
is original Gamma+1, with Gamma+2 possible indices including zero. No real
parameter is rounded. The zero criterion's cluster fiber belongs to N
before this temporal cut; transport to the pre-prefix source remains the
existing actual cluster/rank equivalence, not an implicit identification.

## Frozen source integrations

Explanation43 `59d659f67aea4f3c0eecdc42869477e372d8df18` supplies
`RawIncidence.p1218_currentFreeCut_cPort_fixed_sdiff_iff` and
`p1218_currentFreeCut_singleton_pieceShape` in
[actual singleton shape](../Boltzmann/Molecule/Cutting/Prop1218StageThreeSingletonShape.lean).
Native MONO and actual degree now produce original singleton Two/Three/Four
shape on the same current remainder. Native reachable MONO already has
a producer; arbitrary original global MONO or an original Run is not inferred.

Explanation44 `352cf66d49c2e058f775adafba2628dd88d5ad68` supplies
`RawIncidence.p1218_currentFreeCut_live_seesAtom` in
[actual live visibility](../Boltzmann/Molecule/Cutting/Prop1218StageThreeLiveSees.lean).
Actual strict parent paths and acyclicity recover direction, while the
visible-bond argument proves unaffectedness before restoring the full
original carrier. SAME native live visibility implies SAME original live
visibility without a supplied original correspondence or native NoTwo.

Only these exact new sources are integrated; all existing ROOT dependencies
are unchanged. Original pair shape is separately registered to the owner
as Explanation45. Original priorities, Run/Tally/Four, later stages and full
P12.18 remain internal. No worker ancestry, registry replacement or branch
mutation is part of this file-scoped integration.

## Completed source evidence; pending checkpoint

All five ROOT FIRST scratch strict attempts exited zero, under trust zero,
warnings as errors, autoImplicit false and default budgets:
C2617 15.154s; C2618 16.319s; C2619 16.983s; C2620 24.731s; C2621 27.087s.
All were actually reaped, with source snapshots, empty logs and output hashes.
Independent source/API reviews are retained. Exact C2617/C2619/C2620 checks
are reused; only C2618/C2621 import translations need fresh source checks.

Accepted worker source/audit receipts are separately attributed:
43 first0/34.867s and first0/10.843s;44 first0/40.879s and first0/15.679s.
Their old dependency checks are reused, not reexecuted or counted as fresh
ROOT checks. Full build and four current strict checks including umbrella/audit
are now complete with actual exit0. Final full gate and publication remain pending.

### Completed production evidence (before final full gate)

Sole ROOT session58224 was REAPED with actual exit0: build130.064s,
then four current strict checks116.271s. Two import-renamed sources,
umbrella and public audit all passed with trust0, warnings as errors,
autoImplicit false and default budgets. Three exact ROOT and two exact
worker source checks were separately reused, not counted as fresh runs.
The ordered audit covers38593 declarations,215 axiom-free, using only
Classical.choice, Quot.sound and propext. Source/index pins were unchanged.
Production tree: d032b067ff739360c19c911e743b2d4c57aec12a.
Completion SHA256: b45227181a71498fa67c7c1d9a51a5001b017b47932b42bfd258c3c1ef1fa2bf.
Independent receipt QA SHA256: 7cf4e5e7f8669ca9c5524df663c5bd0523414304379aa5b67fac7b48ffb35884.
ROOT and independent receipt review PASS. Only these six evidence documents
change before the final stable-index gate; no source or registry is changed.

C881 is COMPLETE and ACTUALLY PUSHED at
`5ef95c2845fdccd1ddcd6ba5a0ebb48b88ee3d01`, final full actual0/171.994s,
log `034ddb873ec6619e565c5addba87d7429386c963cf46506f9e455617add24d99`.
Do not repeat its completed gates or publication. MAIN reviewer changes,
isolated worker worktrees and all recovery evidence are preserved.

## Remaining original work

Prove actual zero-component preservation under the real prefix, excluding
new zero components split from positive components, before asserting the
original zero count and root-line consequence. Then assemble physical layers
and the original exception counts. Error-top application, native-to-original
P12.18 execution/tally and subsequent full chapter consumers remain separate.
Only agreed Alexander/BFK literature certificates are external.
