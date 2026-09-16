# Actual E collision counts and event encoding at fixed queries

## Scope

This is a separate continuation after the Remark 4.2 closure commit
`71321e63dfcef0d831bd89b4c51a5433d6041457`, on branch
`worker/extended-separation-eo`, synchronized with verified mainline
`2511e59d7c4d0dabbf0b4bfc1e015ef85a3c968e`.
The separation/non-overlap task does not depend on these new modules.

The new result is AE measurability of actual collision counts and actual
sorted strict-past collision events at a fixed observation time. Each event
jointly records a real time and an unordered pair of original physical
particle labels. Its definition reads the genuine trajectory's collision
finset, not a selected word. The whole countable sequence of ranks is also
AE measurable at a fixed query.

The strict-past convention is `[0, q)`. The closed-interval count uses
`[0, q]` and is handled separately by the existing fixed-time collision
nullity. At `q = 0`, the strict count is identically zero, all strict-past
event ranks are absent, and the closed count is zero almost everywhere.
There is no assertion that collisions at every query are absent on one
common full-volume set. No measurability jointly in `q` is claimed.

## Proof construction

1. The common measurable good domain and its disjoint priority branch
   partition are reused from `ExtendedAECommonMeasurableGoodDomain` and
   `ExtendedAEPriorityBranchPartition`. Countably many fixed-word length
   functions glue to a measurable natural-valued function.
2. `BareExtendedFiniteHistoryWordRigidityAE` identifies each admitted word's
   length with the actual strict-past collision count. This proves
   `AEMeasurable` for the count without assuming measurable word selection.
3. Outside the original exceptional set and the null set of collisions at
   the fixed query, the closed collision set equals its strict-past part.
   The closed count is therefore AE equal to the measurable strict count.
4. A new recursive word event reader uses the actual preceding collision
   updates. It records the selected real time together with the physical
   labeling's unordered pair. For each fixed word and rank it is measurable.
5. A stronger rigidity induction proves the event-by-event correspondence:
   every word event equals the corresponding actual sorted collision time
   and its unique physical unordered pair. Actual pair uniqueness uses
   equality up to exchanging the two labels. Word length and final output
   alone are not used as a substitute for event correspondence.
6. The existing uniform initial-contact and outgoing boundary exclusions
   discharge the deterministic rigidity hypotheses on one initial AE set
   before all certificates, queries, labelings and admitted words.
7. Measurable fixed-word event readers glue on the same priority cells.
   Actual event correspondence identifies that measurable function with the
   direct trajectory-based event reader almost everywhere. Countable-product
   measurability covers all ranks at each fixed query.

The physical pair carrier has its finite discrete measurable structure.
The optional joint event carrier has the usual disjoint-sum structure:
Borel real time times the finite pair carrier, plus one absent-event point.
The real-time event space is not given an artificial discrete structure.

## Main interfaces

The following declarations are in
`Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput`:

- `extendedStrictPastCollisionCount`
- `aemeasurable_extendedStrictPastCollisionCount`
- `extendedClosedCollisionCount`
- `ae_extendedClosedCollisionCount_eq_strictPast`
- `aemeasurable_extendedClosedCollisionCount`
- `extendedStrictPastCollisionCount_zero`
- `ae_extendedClosedCollisionCount_zero`
- `extendedActualCollisionEvent`
- `extendedActualCollisionEvent_of_not_mem`
- `extendedActualCollisionEvent_of_mem`
- `extendedActualCollisionEvent_zero`
- `aemeasurable_extendedActualCollisionEvent_of_lineLabeling`
- `aemeasurable_extendedActualCollisionEvent`
- `aemeasurable_extendedActualCollisionEventSequence`

The actual trajectory-level event data are
`RegularTrajectoryOn.strictPastCollisionPair`, its specification and
uniqueness theorem, and `RegularTrajectoryOn.strictPastCollisionEvent`.
The deterministic event correspondence is
`ExtendedDynamicsCertificate.openGapWord_event_correspondence_of_boundaryExclusion`.
Its uniform AE version is
`Boltzmann.Molecule.ae_bareExtended_allFiniteQueries_openGapWord_event_correspondence`.

The branch module additionally exports the fixed-word event readers,
their measurable and recursive laws, exhausted-rank equivalences, explicit
finite-pair and optional-event measurable structures, general disjoint-cell
gluing, and constructed measurable priority-index/event readouts. All 36
new public declarations are registered once in each of
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`.

## Remaining assumptions and exact conventions

The final actual count/event theorems take the existing guarded
`Proposition45AlexanderAERegularityInput reading context`. Its original
context supplies `d >= 2` and positive diameter. It supplies genuine
certificates only off its original exceptional null set, bounded-horizon
collision finiteness, and fixed-time collision nullity; there is no total
certified trajectory premise. Existing common-domain and rigidity theorems
are reused as proved results.

The count reads the existing total raw `flowMap`, whose identity fallback
on the original exceptional set has no claimed dynamical meaning. The
event code returns `none` on that set and at exhausted ranks. Off that set
it is exactly the sorted actual event of the same selected certificate.
The combined event code includes both its time and its unordered original
physical pair. Neither a word selection nor a trajectory selection is
assumed measurable. No additional regularity or conclusion-shaped premise
is introduced. No core definition, E/O comparison, profile, or BFK module
is changed.

The whole-event sequence theorem is for each fixed `q`, as requested.
Strict-past event correspondence itself has a stronger single AE domain
before all queries. The closed-count identification uses the supplied
fixed-time exception and must retain its fixed-query quantifier order.

## Source map

Locked source: arXiv:2408.07818v3; SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Definitions 3.7 and 4.1 (printed pp. 27 and 35) supply actual collision
and E dynamics. Proposition 4.5(1) and its complete Appendix A proof
(pp. 35 and 186-188) supply the explicit Alexander regularity boundary.
Definition 7.3 and Remark 7.4 (p. 64) explain collision event times and
free-transported line phases used by the existing word branches.
The new measurable count and event encodings are formal interface lemmas
for these actual dynamics, not separate numbered assertions quoted from
the paper.

## Verification

Verification completed on 2026-09-16. Every process below was reaped with
exit code `0`:

- All four new modules and the regenerated umbrella compiled with
  `lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`
  at default resources.
- `bash scripts/verify.sh` passed all ten stages; the full build completed
  11,360 jobs. The existing examples stage explicitly skipped the absent
  `Boltzmann/Examples.lean` target.
- Strict axiom audit passed for 17,524 declarations, using only
  `Classical.choice`, `Quot.sound`, and `propext`.
- The umbrella covers 2,704 modules; the trust audit checked 2,705 Lean
  files; the blueprint checker resolved 19,677 declarations.
- Import layers, English documentation, documentation links, and generated
  and dependency-file cleanliness passed.
- All 36 new public declarations occur exactly once in both registries;
  `git diff --cached --check` passed.

Generated files were staged before the full verification. The full log is
`tmp/extended-separation/verify-event-encoding.log`; strict logs are
`strict-event-branch.log`, `strict-collision-count.log`,
`strict-event-correspondence.log`, `strict-event-ae.log`, and
`strict-event-umbrella.log` in the same ignored directory. Successful
strict commands emitted no diagnostics. No proof placeholders, project
axioms, trust bypass, or compiler-resource increases were introduced.

Independent review checked actual sorted-time and pair correspondence,
absence of measurable-choice assumptions, proper optional-event measurable
structures, and fixed-query endpoint conventions. Verification logs are
retained under ignored `tmp/extended-separation/`.
