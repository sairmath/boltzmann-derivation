# Author correction to Definition 3.17, Footnote 6

Status: author-side correction verified. All 719 required source checks,
all 348 public declaration audits, and all five combined boundary consumers
pass. The public declarations and boundary consumers use only `propext`,
`Classical.choice`, and `Quot.sound`. Source, output, direct-import and log
hashes are retained in `tmp/AUTHOR317_BATCH/review_manifest.json` when frozen.

This restores the [Chapter 3 local translation scope](CHAPTER3_LOCAL_TRANSLATION_C989.md)
under the author's corrected convention. Independent integration remains
pending. Proposition 3.25's proof belongs to Chapters 4--5; no complete
Chapter 5, 6 or 7 claim is made. Earlier first-band obstruction reports
refer to the superseded printed-band implementation.

## Actual temporal contract

[PrescribedLayerBand](../Boltzmann/Molecule/PrescribedLayerBand.lean) defines
the positive physical count by `1 <= n`, `(n-1)*tau < t`, and `t <= n*tau`.
It proves uniqueness, the ceiling formula, positive first-layer membership,
and membership of each positive grid time in its own layer. The generic
prefix index separately admits only `(n=0, t=0)` at zero. The zero-time
convention is retained from the repository; it was not newly confirmed by
the author's positive-time clarification.

[Governing](../Boltzmann/Molecule/Governing.lean) now consumes this actual
contract. Zero-layer certificates imply terminal zero. Positive reductions
read back the positive band and unique ceiling count. The history remains
the closed interval `[0,t]`; every earlier event layer remains closed; the
last event window remains `[(n-1)*tau,t]`.

[CompletedPrescribedReduction](../Boltzmann/Molecule/CompletedPrescribedReduction.lean)
no longer adds a special first-band disjunction to the incorrect later
bands. Its historical completed API uses exactly the corrected positive
band. Both directions between that API and prescribed reductions preserve
every geometric field, with identity round trips. Existing event maps,
maximal pieces, particle labels and side incidence are reused.

The actual arbitrary-query producers use `ceil(t/tau)`, replacing their
floor-plus-first-band case split. The original terminal and physical clock
are unchanged. [PhysicalCollisionWordPrescribedLayers](../Boltzmann/Molecule/PhysicalCollisionWordPrescribedLayers.lean)
also derives that the stored final-layer clamp is inactive for every event
in the actual corrected history. Projected-word restriction reuses the
original closed-word construction at the same `n*tau` horizon.

[AlexanderPrescribedIncomingCutReduction](../Boltzmann/HardSphere/AlexanderPrescribedIncomingCutReduction.lean)
constructs the earlier cut strictly between `(n-1)*tau` and `t`. This lower
bound follows from the actual band; the former extra `n*tau<t` premise is
removed. The genuine incoming-event cut construction, actual word, parse,
event correspondence and maximal-piece realization are retained.

## Exact relative layer inheritance

[Definition317GeometricPrescription](../Boltzmann/Molecule/Definition317GeometricPrescription.lean)
restores the original atom's exact local layer in every relative witness
quantified by the actual gate. The former `min last localLayer` field
allowed future-layer aliases and is not claimed equivalent to this corrected
predicate. The original exact positive-candidate certificate maps into it
without changing any geometry. Its retained-layer upper bound is derived
from the candidate's existing layer type; the former clipped readback is
then a consequence because its clamp is inactive.

The two actual producers reuse their existing physical prefix constructions.
For each retained original atom, its own event time is strictly before the
query and at least the original local layer's lower endpoint, while the
query is at most `n*tau`. This proves its layer is at most `n` without a new
layer-alignment premise. The general producer additionally reuses the
original strict associated time domain and clock-origin shift. The first
band now specializes the same positive-band construction.

The relative layer readback also compares the final layer of an arbitrary
alias with that of its matched actual event. It does not identify these two
ambient atoms, or insert an alias's candidate time into that alias's original
strict time domain. This layer and time readback also derives the candidate's own original
strict associated time domain, using its matched actual events rather than
assuming that domain or original-atom identity. Same-final-layer repeated-pair
and already-past residual cases still require geometric or history arguments.

## Geometric consequences and nonvacuity

Early-layer coverage now compares the earlier event's upper endpoint to
`(n-1)*tau<t`. The residual initial-atom gate is strengthened from a
final-or-next-layer disjunction to equality with the actual final layer.
The same equality is propagated to the existing Chapter 5 mixed-history
and repeated-pair witnesses; no repeated pair or original identity is
removed.

[ConcreteHistoryOracleFirstBandObstruction](../Boltzmann/HardSphere/ConcreteHistoryOracleFirstBandObstruction.lean)
retains the explicit admissible head-on path. Its new prescribed-reduction
example places the genuine collision at `tau/4` and the terminal at
`tau/2`, for every positive width and diameter and every dimension at
least two. The existing full one-collision associated reduction supplies
all geometry, transported to the original width and exact partial horizon.
There is no supplied contact, event map or target reduction premise.

## Retired obsolete declarations

The exact seventeen retired public names are listed in
`tmp/AUTHOR317_BATCH/declarations.json`, with their new replacements.
Their registry and axiom-audit entries are removed. The exact per-name map
is recorded in `tmp/AUTHOR317_BATCH/retirement_map.json` and below. Historical module
paths remain so unrelated imports and retained valid geometry are reused.

| Former implication | Corrected treatment |
| --- | --- |
| A query before tau has index zero | Positive queries through tau have index one; zero is confined to time zero. |
| The oracle therefore selects the zero view | Positive histories cannot select zero; only the zero-time view is forced empty. |
| Every positive reduction requires tau <= t | A positive reduction requires `(n-1)*tau<t<=n*tau`; in the first band its highest layer is one. |
| A first-band collision refutes global oracle soundness | Retired: that inference depended on the wrong index. The real collision construction is retained. No new global soundness theorem is asserted. |
| Selected atoms are empty before tau, hence cannot cover collisions | The empty-at-zero readback replaces the first assertion. Independent empty-carrier collision-exclusion lemmas remain unchanged. |

| Retired declaration (after its namespace prefix) | Reason and replacement |
| --- | --- |
| `SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle.selected_eq_zeroLayer_of_lt_tau` | Incorrect before-tau zero-index branch. selectedLayerIndex_eq_one_of_firstBand and selected_ne_zeroLayer_of_pos |
| `not_definition43ReductionRelationSemanticallySound_of_firstBandCollision` | Used the incorrect forced-zero view at positive time. Retired implication; exists_admissible_firstBandCollision_prescribedReduction retains and realizes the physical example. |
| `not_definition43ReductionRelationSemanticallySound_twoParticles` | Specialized the preceding incorrect implication to the real head-on example. Retired implication; the same head-on collision and its genuine partial-layer reduction remain. |
| `not_nonempty_definition43HistoryReductionWitness_of_firstBandCollision` | Split a selected view using the incorrect band, excluding both branches. Retired implication; only not_nonempty_definition43ZeroLayerHistoryWitness_of_strictPastCollision remains as a genuine zero-carrier exclusion. |
| `not_nonempty_prescribedTopologicalReduction_of_lt_tau` | Used the obsolete tau_le_terminal lower bound. highestLayer_eq_one_of_firstBand and the explicit inhabited partial-layer reduction |
| `not_nonempty_semanticallyCertified_twoParticle_truncationContext` | Lifted the incorrect two-particle oracle impossibility. Retired implication; the certified context type is unchanged and reads index one in the first band. |
| `not_semanticallySound_prefixOracle_of_firstBand_collision` | Combined the incorrect zero index with genuine interior collision exclusion. Retired implication; not_zeroLayer_historyReductionWitness_of_interior_collision is retained unchanged. |
| `not_semanticallySound_twoParticle_prefixOracle` | Specialized the preceding incorrect implication to a real collision at one. Retired implication; exists_twoParticle_admissible_collision_at_one is retained unchanged. |
| `prescribedLayerIndex_eq_zero_of_lt_tau` | Incorrect positive-time layer count. prescribedLayerIndex_eq_one_of_firstBand |
| `section15_not_nonempty_definition48GrandCanonicalDynamics` | Used the two-particle sector impossibility, itself inherited from the wrong band. Retired implication; Definition48GrandCanonicalDynamics is unchanged, with no replacement existence claim. |
| `section15_not_nonempty_definition48SectorDynamics_twoParticles` | Used the certified-context impossibility at positive layer one. Retired implication; Definition48SectorDynamics.prefixLayerIndex_eq_one_of_firstBand |
| `section15_not_nonempty_semanticallyCertified_twoParticles` | Used not_definition43ReductionRelationSemanticallySound_twoParticles. Retired implication; SemanticallyCertifiedDefinition43TruncationContext.prefixLayerIndex_eq_one_of_firstBand |
| `PrescribedTopologicalReduction.tau_le_terminal` | Incorrect lower endpoint for the first and subsequent positive bands. terminal_pos, positive_band and highestLayer_eq_one_of_firstBand |
| `UniqueCMoleculePrefixReductionOracle.alexander_completed_eq_empty_of_lt_tau` | Read the incorrect before-tau empty selection. alexander_completed_eq_empty_at_zero |
| `UniqueCMoleculePrefixReductionOracle.alexander_no_incomingCollisionEmbedding_before_tau` | Combined the incorrect empty selection with a true empty-carrier exclusion. Retired first-band corollary; alexander_no_incomingCollisionEmbedding_of_completed_empty is retained unchanged. |
| `UniqueCMoleculePrefixReductionOracle.alexander_no_realized_prefix_covering_collision_before_tau` | Combined the incorrect empty selection with a true empty-realization exclusion. Retired first-band corollary; alexander_no_realized_prescribedReduction_of_completed_empty is retained unchanged. |
| `UniqueCMoleculePrefixReductionOracle.alexander_view_eq_empty_of_lt_tau` | Selected the empty view from the incorrect zero index. alexander_view_eq_empty_at_zero |

The three former
[Section15PhysicalSourceObstruction](../Boltzmann/HardSphere/Section15PhysicalSourceObstruction.lean)
results had the following exact dependency chain:

1. `section15_not_nonempty_semanticallyCertified_twoParticles` used
   `not_definition43ReductionRelationSemanticallySound_twoParticles`,
   which used the old forced-zero first-band selection.
2. `section15_not_nonempty_definition48SectorDynamics_twoParticles` used
   that certified-context impossibility at the existing positive layer one.
3. `section15_not_nonempty_definition48GrandCanonicalDynamics` used
   that sector impossibility at particle number two.

All three are retired. The replacement reads index one at positive
first-band queries directly from the existing certified context and
sector component. `Definition48SectorDynamics`,
`Definition48GrandCanonicalDynamics` and their physical correlation
consumers are not replaced by a weaker source type. No new Chapter 15
estimate or construction of global semantic soundness is claimed.

Strict-past collision transport, interior velocity-germ locality, the
unit-diameter physical radial path, explicit admissible collision examples,
and both independent empty-retained-carrier exclusion lemmas are retained.
Only implications that require the superseded band are retired.

## Verification boundary

Checks use trust zero, warnings as errors, no auto-implicit parameters and
default resources. The current required source dependency closure contains
719 modules, all of which have passed, including formerly missing local compiled
dependencies and six added free-tail and identity consumers. Passed checks
from the earlier scope are reused only when all hashes still match;
the fixed 719-item snapshot retains all four formerly missing dependencies
even after their artifacts exist. Every changed
semantic ancestor in this closure must be rebuilt; old artifacts that used
the former band are not evidence for the corrected results. The previous
sqrt-d norm batch is not reimplemented or independently rerun as a task.
No sorry, new axiom, increased budget, target-equality premise or diagnostic
suppression is introduced. Independent integration remains separate from
this author-side validation. The unaffected dependency snapshot records
225 ancestors against fixed integration source blobs, matching artifacts
or existing strict receipts, with identical toolchain and Lake configuration
in `tmp/AUTHOR317_BATCH/dependency_provenance.json`. No affected ancestor
is justified by that unaffected snapshot.

`tmp/AUTHOR317_BATCH/BoundaryConsumers.lean` checks the explicit colliding
partial first layer, an inhabited positive-grid reduction, the actual
empty geometric prefix at zero for every history, actual zero-time geometry
of the history's free continuation with one maximal piece per original
particle, and unique grid-layer readback. All five pass the combined strict
check `author317_boundary_consumers02` with only `propext`, `Classical.choice`,
and `Quot.sound`. The 348-declaration public audit also passes as
`author317_public_audit01`. The zero-time constructions do
not assert existence of a globally semantically sound selected oracle.
The standalone zero-geometry consumer has passed its preliminary strict
check (`author317_zero_geometry01`) and uses only `propext`,
`Classical.choice`, and `Quot.sound`. That unchanged standalone check was
reused; it was not rerun for this batch.
