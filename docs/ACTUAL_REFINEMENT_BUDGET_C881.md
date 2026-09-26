# C881: actual refinement budget and complete-component Gamma bound

## Paper step and closure label

Locked v3 source SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`,
Definition 12.8 and Proposition 12.9 proof Parts 1--2, printed pages137--138.
The original proof counts cyclic clusters, observes that each separating
O-deletion increases the number of occupied components, and then observes
that joining C-clusters along the auxiliary forest adds no recollision rank.

**Actual full regular-F application of P12.9(1)--(2): proved locally.**
The SAME constructed legal prefix preserves original labels, has deletion
count bounded by the original physical-layer recollision number, and has
every complete component of its actual temporal cut bounded by original
Gamma. This is not all of P12.9, P12.18, Chapter12 or Theorem1. Chapter12
remains ACTIVE; necessary13 serves12, then whole13/14/15 in order.

## Explicit producer/consumer chain

Names below use namespace `Boltzmann.Molecule` unless explicitly noted.
Every explicit public name is registered exactly once; private helpers are
excluded. The source freeze lists all eight exact production source hashes.

| Actual producer | Original hypotheses and new conclusion | Actual consumer |
| --- | --- | --- |
| `MoleculeData.exactLayerPositiveComponentNumber`, `ODeletion.exactLayerPositiveComponentNumber_lt_of_separating` in [marked growth](../Boltzmann/Molecule/ActualMarkedComponentIncrease.lean) | Actual layer-local separating deletion strictly increases the literal positive-cluster owner-image cardinality; no supplied count-growth law. | Actual prefix induction. |
| `ODeletionPrefix.stepCount`, `stepCount_add_positiveComponentNumber_le`, `stepCount_le_original_layer_recollision`, `MoleculeData.exists_actualExactLayerRefiningPrefix_bounded` in [prefix budget](../Boltzmann/Estimates/ActualRefiningPrefixCount.lean) | SAME actual prefix and original layer; count bounded by original recollision through original cyclic inventory. Constructor supplies target, forest, full source preservation and original-positive terminal uniqueness. | Terminal cluster budget. |
| `RawIncidence.circuitRank_lineCollision_eq_cCollision_add_deletedCluster`, `circuitRank_atomBond_eq_skeleton_of_deletedCluster_forest`, `MoleculeData.sum_exactCluster_rank_eq_atomBond_of_forest` in [actual rank decomposition](../Boltzmann/Estimates/ActualAuxiliaryRankDecomposition.lean) | Exact all-atom/C-only/auxiliary graph rank identities; auxiliary forest makes the extra rank zero. Empty-line components retained. | Actual canonical singleton restriction, not termwise inference from a global sum. |
| `Boltzmann.HardSphere.moleculeComponentRecollisionNumber_eq_exactClusterSum_of_forest`, `layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest` in [component rank](../Boltzmann/Estimates/ActualComponentClusterRank.lean) | EACH actual complete component rho equals its exact owner-fiber rank sum; arbitrary physical source uses the actual cut's constructed singleton bounds. | Actual regular-source Gamma consumer. |
| `MoleculeData.exists_actualExactLayerRefiningPrefix_clusterSum_bounded` in [terminal budget](../Boltzmann/Estimates/ActualTerminalClusterBudget.lean) | Original cluster cap and nonnegative Gamma; target positive-fiber uniqueness follows internally from the SAME original terminal law and pointwise rank correspondence. All-zero and empty fibers handled. | Actual regular-source Gamma consumer. |
| `Boltzmann.HardSphere.exists_actualRefinedLayer_componentRecollision_le_of_exactF` in [actual application](../Boltzmann/Estimates/ActualRefinedComponentBound.lean) | Original `ExactIsFRepresentative`, original full molecule and physical layer. Existing Section10 cap and Definition3.20 forest are supplied internally. Constructs SAME target/prefix, label preservation, original count and ALL actual cut-component Gamma bounds. | Removes the component-rank/cap prerequisites for the forthcoming actual Lemma12.7 application. |

The final theorem's input does NOT contain a successful refinement, target
forest, target count, target component budget, termwise rank correspondence,
or a target-F predicate. Fullness stays explicit; bare exact-F membership
does not itself assert it. The target labeling uses the inverse of the
actual composed line equivalence and the SAME original label embedding.
Every target complete component, including an isolated empty line, is
covered by the actual cut-component equivalence's surjectivity.

## Frozen worker integration and unchanged internal premises

Explanation42 commit `3a4504f4115c26b6968926a0d243114fea493b9f`, source
[current-cut deletion](../Boltzmann/Molecule/Cutting/Prop1218StageThreeCurrentCutDeletion.lean),
supplies `p1218_currentCut_newlyFixedPortsAt_sdiff`,
`p1218_currentFreeCut_newlyFixedPortsAt_sdiff`, and
`p1218_currentFreeCut_degree_sdiff` in `Boltzmann.Molecule.RawIncidence`.
These are actual SAME selected carrier/current-cut event and degree laws.
Originally broken O forms are not identified as equal fixed orientations.
C-fixed/singleton/pair/SeesAtom, native Run/Tally/NoTwo/Four and full P12.18
remain separate. Registered Explanation43 is NOT included in this cohort.

Frontend10 commit `9cb5e59ee980b89d5d064d789977335595083dd0`, source
[same-split AL-prime factors](../Boltzmann/HardSphere/Section5PhysicalSplitAllowedPrimeFactorIndependence.lean),
supplies `retainedEquation529Boundary_allowedPrimeNoninteractionFactor_eq`
and `retainedEquation529Boundary_allowedPrimeNoninteractionMultiplier_eq`
in `Boltzmann.HardSphere.Definition510Equation525526PhysicalSplitBoundary`.
Actual confluence, complete data isomorphism, original labels and selected
raw edges are proved, not assumed. The product theorem calls the per-index
factor theorem on the SAME original AL-prime index, retaining off-support
values and the empty product. Two genuine conditional interaction-context
builders and full-axis time-disjointness realization remain internal inputs.
This is not full-operator equality, printed (5.15) or P3.25.

Only these two new frozen source files are integrated, with existing exact
ROOT dependencies unchanged. No worker ancestry/registry replacement,
branch mutation or old-cache-wide re-audit. All worker packet checks are
separately attributed in the ROOT acceptance records.

## Actual completed source evidence and pending checkpoint

ROOT scratch checks, all ordinary strict trust-zero flags: C2611 second
actual0/27.985s; C2612 fourth actual0/16.004s; C2613 first actual0/15.197s;
C2614 first actual0/35.727s; C2615 second actual0/16.353s; C2616 second
actual0/16.281s. Failed attempts remain preserved. The last repairs were
dependent local binder order/layer unfolding and a namespace qualification,
not changes to mathematical premises. Independent source/API reviews passed.

After import-only production translation, FIVE ROOT sources are scheduled
for current strict checks, plus umbrella and full public audit. Exact C2613
source and two accepted worker source checks are reused separately.
Explanation42 final source actual0/29.711s, target audit0/15.383s;
frontend10 source first0/18.063393792s, audit first0/15.796355417s.
These are completed source receipts, NOT a completed ROOT production/full
gate. Combined production and unchanged final verification remain pending.

C880 is COMPLETE and actually pushed at
`25e512d805aad65d7db5f520d47656957c635f77`, unchanged full gate actual0/179.417s.
Do not repeat it. C881 publication requires stable intended-index production,
completed receipt QA, evidence-only document update, unchanged final full
gate, final QA and ordinary verified push with fresh remote guards.

### Completed production evidence (before final full gate)

Sole ROOT production session57337 was reaped with actual exit zero:
combined build137.791s, then seven fresh strict checks169.654s. Five
import-renamed sources, umbrella and full public audit all exited zero under
`--trust=0 -DwarningAsError=true -DautoImplicit=false`, with default budgets.
One exact ROOT and two exact worker source checks were reused separately.
The complete ordered audit covers38583 declarations,215 axiom-free, and
only `Classical.choice`, `Quot.sound`, `propext`.
ROOT and independent completed-receipt QA passed on production tree
`b04935d0bb40d0b048324f5aff5fcf66d4c54814`.
Completion SHA256:
`c633be824b463f6c7551bd3b0d043c99e031b443b0e18ff083326cbc8ff0f211`.
Independent receipt QA SHA256:
`7ceb8ce9f2d9fafba50ce62eeaeca1d9873e764f98704aad5af61669ea291166`.
This evidence-only update supersedes the pending-production sentence above.
The unchanged final full gate, final QA and ordinary verified publication
remain pending at this record. Mathematical scope and residuals are unchanged.

## Remaining original obligations

Actual Lemma12.7 thin-layer construction/assembly, zero-thin-layer preservation
and the original component counts, P12.9(5)--(8) exception bounds, appropriate
error-source top-layer provenance/application, native P12.18 Stages1--6 and
the Chapter12 actual downstream chain remain internal. Existing error cap
below the top and the actual top-error-source producer are not relabeled
missing, but have not been consumed by the new regular-source endpoint.
No arbitrary ambient survivor representation or new desired-result record
substitutes for those proofs. Only agreed Alexander/BFK certificates remain
external; the actual graph correspondence used here is already proved.
