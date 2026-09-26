# Original exact-cluster ranks through actual layer refinement

## Paper step, hypotheses and actual consumers

Definition 12.8(1) and Proposition 12.9, proof Parts 1--2, printed pages
137--139, use the ORIGINAL cyclic clusters while deleting separating
O-atoms. The authority remains arXiv:2408.07818v3, PDF SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
C879 constructs the actual legal terminating prefix, using its then-current
cluster ranks. C880 proves individual original-cluster rank preservation,
and applies it to that SAME constructed target and trace. No individual
rank equality is inferred from an aggregate rank identity.

The one-step theorem takes an actual `ODeletion`, a physical layer and the
literal condition that its deleted site lies in that layer. The surgery
already supplies its certified source/target well-formedness and actual
replacement-edge maps. Exact layer O-connectivity, bond membership and
both C endpoints are transported through those maps. The resulting graph
isomorphism preserves each cluster's own integer circuit rank. No fullness,
forest, target budget or rank correspondence is required for this step.

`ODeletionPrefix.exactLayerClusterRecollisionNumber_map` composes this law
on an existing actual prefix and its `IsExactLayerRefining` predicate. The
predicate provides actual per-step sites and separation witnesses, not a
rank equality. The line and cluster equivalences, value and owner readbacks,
dependent physical-layer casts and rank transport are constructed internally.
All occurring lines, C-empty clusters and isolated empty lines are retained.

The direct existence consumer
`MoleculeData.exists_actualExactLayerRefiningPrefix_originalRanks` takes
only original well-formedness, fullness, the physical layer and its auxiliary
forest. It calls C879's actual existence theorem once. If two original
positive-rank cluster owners have mapped lines in one terminal complete
component, they must be the SAME original cluster. Target, actual legal
trace, fullness, forest and terminal conclusion are outputs. A complete
component may split; no source/target component bijection is asserted.

The independent numerical input counts the literal positive exact-cluster
filter of the SAME original layer. Each positive integral rank is at least
one, and the existing original-layer total-rank estimate bounds their sum.
This proves the cyclic-cluster count bound without forest or fullness.
The actual deletion-count argument still needs strict growth of the number
of complete components occupied by those markers; C880 does not assume it.

## Exact ROOT declarations

All names below are in `Boltzmann.Molecule`.

| Source under `Boltzmann/` | Explicit public declarations | Role |
| --- | --- | --- |
| `Molecule/ODeletionExactLayerOvSegments.lean` | `ODeletion.sameLayerOvSegment_edgeMap_iff` | Exact physical-layer O-relation on actual replacement edges. |
| `Molecule/ODeletionExactLayerBonds.lean` | `ODeletion.layerCSkeletonBondEquiv`, `ODeletion.layerCSkeletonBondEquiv_segment` | Actual layer bond carrier and segment readback. |
| `Molecule/ODeletionExactLayerClusterRank.lean` | `ODeletion.exactLayerClusterRecollisionNumber_map` | Own-cluster graph isomorphism and termwise integer-rank equality. |
| `Molecule/ActualPrefixClusterRank.lean` | `ODeletionPrefix.exactLayerLineEquiv`, `exactLayerClusterEquiv`, `exactLayerLineEquiv_val`, `exactLayerClusterEquiv_clusterOfLine`, `exactLayerClusterRecollisionNumber_map`; `MoleculeData.exists_actualExactLayerRefiningPrefix_originalRanks` | SAME surgery-order maps and original-rank terminal consumer. |
| `Estimates/ActualLayerCyclicClusterCount.lean` | `ActualLayerRecollisionBudget.card_positive_exact_clusters_le_original_layer_recollision` | Original positive-cluster count bounded by original physical-layer recollision number. |

The already registered `ODeletionPrefix.bounds_eq` from
`ActualPartialDeletionLiteralInput` is reused, not redeclared. The count
source lives in Estimates because it consumes an existing Estimates result;
no import-layer policy or verification script is changed.

## Reviewed native-cut deliveries and their actual use

Two frozen Explanation sources are integrated file-scoped, without merging
old worker ancestry or copying whole worker registries:

- `61c3f344eb06dd1727f8775b6248217d2fa14e46`:
  `Molecule/Cutting/Prop1218StageThreeSelectedCutClasses.lean`.
  `RawIncidence.p1218_selectedCut_sameMaximalOvSegment` constructs the
  actual selected-side class connection; `p1218_selectedCut_segmentAtoms`
  consumes it for actual segment atoms = original segment atoms intersect A.
  Original line-path and acyclicity suffice, with literal selected ports.
  Affected classes, inherited nonbond ends and both orientations are included.
- `82e078a2fa084cb2e39c40fac36a2b9e7c111e4d`:
  `Molecule/Cutting/Prop1218StageThreeSelectedCutDeletion.lean`.
  `RawIncidence.p1218_selectedCut_segmentIntact_sdiff_iff`,
  `p1218_selectedCut_fixed_sdiff_iff` and
  `p1218_selectedCut_newlyFixedPortsAt_sdiff` supply the exact subsequent
  deletion correspondence between SAME selected N1 and current N0 for
  T contained in A. They consume the class/carrier producer above. This is
  not an original-M dead-O initial fixed-form equality or a Run/Tally law.

These are actual Stage 3 geometry producers, not additional target records.
The original-current dead-O event/degree comparison is the separately
registered Explanation 42 task, NOT part of this frozen cohort. Later
C/pair/shape/SeesAtom, Run/Tally/NoTwo/Four and remaining stages are internal.

## Reviewed frontend deliveries and one removed joint premise

Frozen frontend eighth `389b27be26d677c7c660cedb4e21f657de0f1d95` adds
`HardSphere/Section5ComposedTrajectoryAdmissibility.lean` and theorem
`Boltzmann.HardSphere.definition53ComposedUnionTrajectory_admissible_of_disjoint_discontinuities`.
It constructs admissibility of the actual two-block composed trajectory from
the supplied partial-dynamics realization, full-axis disjoint event times
and discreteness of their union. It does not replace it by independently
selected dynamics on the union particle set.

Frozen ninth `0cf8ab9137f1f4f88a2cf3aad6706607bf5249f0` adds
`HardSphere/Section5ComposedTrajectoryEventRegularity.lean` and the public
`Boltzmann.HardSphere.definition53PartialDynamics_discontinuityTimes_isClosed`
and `definition53ComposedUnionTrajectory_admissible_of_disjoint_event_times`.
The SAME semantic context at T+1 gives finiteness of all actual event times
up to T, including zero and T via strict-prefix collision transport. This
implies closedness. Together with individual discreteness, it supplies
union discreteness to the eighth theorem, eliminating that caller premise.
The semantic context's realization and full-axis time disjointness remain
inputs. Neither AE source realization, physical (5.15), nor P3.25 is closed.

## Verification, provenance and remaining scope

All nine sources have accepted exact strict checks with default proof
budgets and `--trust=0 -DwarningAsError=true -DautoImplicit=false`. C2608's
two injectivity eta repairs and C2609's unused-binder repair retain their
failed attempts. A source review found C2609 duplicated an existing theorem;
the exact import/reuse repair passed fresh strict checking, actual exit zero
in 14.220 seconds. The prior collision-bearing successful scratch check and
blocked integration review remain historical evidence, not umbrella success.

Promotion changes only the three scratch import names in C2607--C2609.
These three production sources require fresh strict checks; two byte-exact
ROOT sources and four byte-exact frozen worker sources reuse their accepted
strict receipts separately. The combined build, umbrella/public audit and
unchanged full verification remain required before publication. Explicit
public declarations are registered once; private declarations are excluded.
The exact source hashes are in `ACTUAL_ORIGINAL_CLUSTER_RANK_C880_SHA256.txt`.

C879 was actually pushed at `7f96b80f162815f3985928f1868eb5355c9b1b34`
after corrected unchanged full verification, actual exit zero / 140.627s.
Its initial layer-location failure remains preserved; no verification policy
was weakened. C880 production/full verification and publication are pending
at this initial record; no success is inferred from staging or reviews.

Actual marked-component strict increase and prefix length, terminal
component-rank/Gamma, unaffected components and thin-layer assignment remain
internal. No complete P12.9, P12.18, Chapter 12, P3.25, P6.2 or Theorem 1
closure is claimed. Chapter 12 remains ACTIVE; necessary Chapter 13 serves
its critical path, followed by whole Chapters 13, 14 and 15 in order.
Only the agreed Alexander/BFK certificates are external assumptions.

### Completed production evidence (before final full gate)

Sole ROOT production session 34035 was reaped with actual exit zero:
combined build 152.361s, then five fresh strict checks 159.373s. The three
import-renamed sources, umbrella and public audit all exited zero under
`--trust=0 -DwarningAsError=true -DautoImplicit=false`, with default budgets.
The complete ordered audit covers 38565 declarations, 215 axiom-free,
and only `Classical.choice`, `Quot.sound`, `propext`. Two exact ROOT and four
exact worker source checks were reused separately, not rerun or counted
as fresh checks. ROOT production QA and independent completed-receipt QA
both passed on production tree `2f0132a812de61cc10592b03113b0b120db68280`.
Completion SHA256: `47c5d75ea07ce2f15f9742fa4d72d50b9e18e2bd71956c48883e735f289814a8`.
Independent receipt QA SHA256: `a876946a9a6e66b98b08b19739964d0be2b824af5916ae61aad7bf096d5a4048`.
Only this evidence block changes after that production tree. The unchanged
final full gate, final QA and ordinary verified publication are still pending
at this record. All mathematical scope and remaining premises above are unchanged.
