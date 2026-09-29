# Actual pair-union no-cross and ambient component flow

An actual ambient BODY event now implies both original component conditions
of Lemma 5.6: every actual component BODY event and the actual pair-UNION
no-cross event for every distinct component pair, in both orientations.
One physical INITIAL conull set precedes all exact component families.
The already proved actual full-to-component dynamics then factor the SAME
physical full flow on the entire original CLOSED interval.

## Reused collision argument and actual subset comparison

The existing two-jump helper in
[Section5ActualSubsystemCollision](../Boltzmann/HardSphere/Section5ActualSubsystemCollision.lean)
is exposed for reuse without changing its statement or proof. Its existing
finite-gate consumer retains the same source text and statement. No later
chapter collision theorem is imported and no second proof is copied.

[Actual subset collision](../Boltzmann/HardSphere/Section5ActualSubsetCollision.lean)
combines the fixed nested-subset comparison with that helper. Genuine actual
certificates supply ambient admissibility. Every interior collision lifts
to the same physical pair; existing fixed-time collision nullity excludes
the terminal collision on the original input conull set. The conclusion
covers the original closed interval, including its initial endpoint.

[Exact component no-cross](../Boltzmann/HardSphere/Section5TopologicalComponentNoCross.lean)
first derives particle-set membership from the existing exact component
restriction and original physical labels. Actual ambient collisions stay
in their original component by the fixed BODY isolation theorem, so a pair
union is an isolated actual subsystem. A union collision lifts back to the
ambient path, where distinct original components cannot collide. Neither
isolation, component BODY events nor pair no-cross is a caller premise.

[Ambient component flow](../Boltzmann/HardSphere/Section5TopologicalAmbientComponentFlow.lean)
combines this result with the fixed component BODY restriction, then applies
the published actual component-flow comparison. This proves the forward
component-support implication and the actual flow equality under ambient
BODY support. Existing canonical component extraction remains an instance
of the exact family; no new carrier or quotient is introduced.

## Remaining scope

Reverse BODY gluing is still required for the complete support equivalence.
The original raw-operator theorem already holds on component conditions;
its complete ambient support formula awaits that equivalence. The full
possible-overlap noninteraction product, Penrose evaluation, paper
averaging, reverse (5.94), full (5.92), whole-operator (5.88), and remaining
analytic consumers are separate. No ungated Footnote 7 condition is inferred.
Chapters 3 and 4 remain closed; Chapters 6 and 7 remain deferred.

## Verification scope

Three new modules and the one necessarily changed helper module are checked
with strict default resources, trust zero and warnings as errors. Six new
public declarations and the one directly affected existing consumer receive
the standard axiom audit. The old consumer statement and source text are
checked unchanged. No unchanged accepted module is rebuilt and no unrelated
public audit is repeated. Registration, English documentation/local links,
protected files and diff checks are included. Fixed metadata is in
`tmp/CHAPTER5_ACTUAL_COMPONENT_NOCROSS_BATCH/`.
