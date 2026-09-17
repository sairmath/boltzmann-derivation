# Joint AE measurability of actual E collision histories

## Assignment and exact scope

Branch: `worker/extended-events-joint-measurability`.
Worktree: `boltzmann-worker-extended-separation`.
Requested verified base: `92a56a3215873bf434b3630916c9eaf89e0b5b5b` (C483).
The branch was created directly at this commit. Main and other workers'
worktrees are unchanged.

This continuation upgrades the previous fixed-observation-time results to
joint AE measurability in `(q, z)`, with `q` a nonnegative real observation
time and `z` the original initial configuration. Every final joint AE-measurability theorem
uses exactly `(volume : Measure NNReal).prod (volume : Measure (Configuration d N))`.
`ExtendedCollisionJointTimeVolume.lean` supplies the canonical observation
volume because Mathlib did not register a `MeasureSpace NNReal` instance
in the existing project. It is the comap of real Lebesgue volume under the
subtype inclusion, with pushforward proved equal to `volume.restrict (Ici 0)`.
Its sigma finiteness and null singleton property are proved. No probability
normalization or atom at zero is introduced. The actual dynamics and prior
count/event definitions are unchanged.

The targets are the actual strict-past count on `[0, q)`, the actual closed
count on `[0, q]`, actual sorted event times and original unordered physical
particle pairs, and the entire actual strict-past event sequence. Missing
events use the existing `none` code. Separate time and pair projections use
a disjoint absent-event point, retaining their ordinary Borel/finite
measurable structures.

## Exact truncation before measurability

`ExtendedCollisionJointHistory.lean` compares two genuine regular horizons
of the SAME trajectory. The number of events below a sorted event equals
its rank. Applying that characterization to the earlier and later finite
collision sets proves that every retained event has the SAME rank and time.
Uniqueness of the physical unordered collision pair proves pair equality.
A later event lies before the earlier query exactly when its rank belongs
to the earlier history.

Consequently `extendedActualCollisionEvent_truncate` holds pointwise for
all `query <= horizon`, every rank, and every initial configuration. On
exceptional inputs both existing event readers return none. On regular
inputs it is a statement about the actual sorted collision set and pair
witnesses, not about word lengths or final flow output. It includes equal
horizons and the zero query.

## Countable integer reconstruction

`ExtendedCollisionJointEncoding.lean` proves joint measurability of the
strict-time truncation operation on optional physical events. It also
proves measurability of the first-absent-rank decoder on the entire sequence
space, returning zero if an arbitrary sequence has no absent rank. The
actual sequence has present events at precisely the ranks below its actual
finite strict-past count, so this decoder returns that count.

`ExtendedCollisionJointReconstruction.lean` is a generic measurable
reconstruction lemma. For each integer horizon it takes a measurable
representative of the already proved fixed-horizon AE measurable history.
A countable intersection supplies one initial AE set on which all integer
representatives agree. The measurable upper integer `ceil q + 1` is
strictly above every nonnegative query. Truncating that integer history
constructs the joint representative.

`ExtendedCollisionJointMeasurability.lean` discharges the generic
reconstruction identity with the actual rank-by-rank truncation theorem.
It proves a measurable joint representative agreeing with the actual event
sequence for EVERY query on one initial full-volume set. Pulling this AE
agreement to the product measure proves joint AE measurability of the
whole sequence, each event, and the separate time/pair sequences. Decoding
the first absent event gives the actual strict-past count. No measurable
selection of a word or a trajectory is supplied as a premise.

## Endpoint nullity and correct quantifier order

`ExtendedCollisionJointEndpoint.lean` independently constructs measurable
real-valued representatives of each integer-horizon, fixed-rank event time.
Absent events receive the sentinel `-1`, which is outside the nonnegative
observation-time domain. For each integer horizon and rank, equality of
that representative time with `q` defines a MEASURABLE graph in `(q, z)`.
For every fixed `q`, its initial-state section is null by representative
agreement and the original Alexander fixed-time collision nullity field.
Fubini therefore proves that graph product-null. The needed sigma
finiteness of configuration volume is proved from its finite product
structure inside the proof, not retained as a new assumption.

Countably many integer horizons and ranks cover every actual endpoint
collision: choose an integer strictly above its time and use completeness
of the actual sorted collision enumeration. The original representative
exceptions lift to a null cylinder. This proves the guarded actual
endpoint collision set has product measure zero, without assuming its
joint measurability or incorrectly applying Fubini to an arbitrary set.
Closed and strict-past counts agree outside that product-null endpoint set,
so the closed count inherits joint AE measurability.

No initial full-volume set is claimed to have no collisions at every time.
The common initial set used for all-query REPRESENTATIVE AGREEMENT must
not be confused with the product-null set of endpoint COLLISIONS.
The proof of endpoint nullity uses the supplied fixed-time collision law
with its original quantifier order.

## Time zero and remaining assumptions

Time zero remains in the query domain. Existing pointwise laws show that
the strict count is zero and every strict-past event rank is absent at
`q = 0`. The explicit `ae_extendedCollisionJoint_zero` theorem separately
retains this fiber and proves its closed count is zero almost everywhere,
using the fixed-time collision law at zero. It is not inferred by
restricting a product-AE theorem to a null time fiber.

Final dynamical theorems take only the existing
`Proposition45AlexanderAERegularityInput reading context`. The context
retains `d >= 2`, positive diameter, positive `tau`, and its existing
`SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle` field. This
work does not implement or strengthen that pre-existing T-context interface
and does not assume its semantic certification. The input's original T
fields remain in its type; the new E-history arguments do not use those
T conclusions. The existing input supplies genuine certificates off its
one exceptional null set, finite collisions on bounded
horizons, and fixed-time collision nullity; existing fixed-query results
also retain their previously proved dependencies. No certificate on bad
inputs, measurable word choice, joint flow measurability, supplemental
contact regularity, BFK input, or desired joint conclusion is assumed.
There is no restriction excluding empty or singleton particle carriers.

The event code concerns STRICTLY PAST events. This delivery does not change
the existing incoming endpoint convention, redefine closed event sequences,
or claim joint measurability of the full E phase-space trajectory. It does
not modify profile, BFK, E/O, or shared core modules.

## Public theorem inventory

The final result declarations in
`Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput` are:

- `exists_measurable_joint_extendedActualCollisionEventSequence`
- `aemeasurable_joint_extendedActualCollisionEventSequence`
- `aemeasurable_joint_extendedActualCollisionEvent`
- `aemeasurable_joint_extendedActualCollisionTimeCode`
- `aemeasurable_joint_extendedActualCollisionPairCode`
- `aemeasurable_joint_extendedActualCollisionTimeSequence`
- `aemeasurable_joint_extendedActualCollisionPairSequence`
- `aemeasurable_joint_extendedStrictPastCollisionCount`
- `aemeasurable_joint_extendedClosedCollisionCount`
- `ae_extendedCollisionJoint_zero`

The same namespace exposes the actual `extendedActualCollisionTimeCode`
and `extendedActualCollisionPairCode`, the exact
`extendedActualCollisionEvent_truncate` and
`extendedActualCollisionEvent_eq_none_iff`, and the endpoint results
`ae_prod_extended_noCollisionAt`, `extended_endpointCollision_prod_null`,
and `ae_prod_extendedClosedCollisionCount_eq_strictPast`.

`RegularTrajectoryOn` additionally exports
`strictPastCollisionCount_mono_horizon`,
`strictPastCollisionTime_eq_of_le_horizon`,
`strictPastCollisionEvent_eq_of_le_horizon`, and
`strictPastCollisionTime_lt_query_iff`.
The elementary encoding module exports 13 measurable decoding/truncation
and projection declarations, and the generic reconstruction module exports
`exists_measurable_joint_of_integer_reconstruction`. The time-volume module
adds its canonical instance and six explicit measure identifications/properties.
All 42 public new declarations are registered exactly once in each
declaration registry.

## Source map and verification

Locked source: arXiv:2408.07818v3, SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Definitions 3.7 and 4.1 (printed pp. 27 and 35) fix the actual collision and
E rules. Proposition 4.5(1) and its complete Appendix A proof (pp. 35 and
186-188) supply the explicit Alexander regularity boundary. Joint encoding
and integer truncation are formal interface lemmas for these actual
dynamics, not separate numbered paper theorems quoted verbatim.

Verification completed on 2026-09-16. Each of the six new modules and the
full `Boltzmann.lean` umbrella compiled with `lake env lean --trust=0
-DwarningAsError=true -DautoImplicit=false` at default resources; every
final strict-compilation process was reaped with exit code 0.

The complete `bash scripts/verify.sh` process was also reaped with exit
code 0. Its full build completed 11,371 jobs. The umbrella check covered
2,715 modules, the trust audit covered 2,716 Lean files, and the layer check
covered 5,648 internal edges. The axiom audit checked 17,584 declarations,
using only `Classical.choice`, `Quot.sound`, and `propext`. Blueprint
validation checked 19,737 declarations. English-documentation and link
checks passed for 24 documents and 403 local links. The examples target
was skipped by the existing script because `Boltzmann/Examples.lean` does
not exist. Generated/dependency-file cleanliness passed.

All 42 new public declarations are registered exactly once in
`scripts/AxiomAudit.lean` and `blueprint/lean_decls`. Local verification
logs are under ignored `tmp/extended-joint/`, including
`verify-joint.log` and `strict-joint-umbrella.log`. No proof placeholders,
project axioms, trust bypass, or resource increases are used. There are
no remaining proof obligations within the stated joint collision-encoding
scope; the unchanged input boundary is described above.
