# Worker task: physical subsystem and time-window BFK bounds

Repository: https://github.com/sairmath/boltzmann-derivation

Continue the delivered Alexander/BFK work on a separate branch named
`worker/bfk-subsystem-window`. The known published worker base is
`eddcda423dcf20cb64ecfce3e2589b9509786b7a`. Prefer the verified integrated
main once published; it preserves the whole worker history and introduces
the time-shift name compatibility described in
[the integration record](ALEXANDER_BFK_MAIN_INTEGRATION.md).

## Concrete endpoint

Construct the exact internal event carrier for an arbitrary retained
particle subset S over a finite observation window and prove a BFK bound
depending on S.card rather than the full ambient particle count. In the
positive-event case, construct its actual physical finite trajectory.
This must be a provider for real trajectories, not an assumed restricted
certificate or a bound on an arbitrarily supplied collision word.

Handle the zero-event case separately. In particular, the existing
PhysicalFiniteTrajectory stores total dummy maps `first, second : Nat ->
Fin N`, so it cannot be inhabited at N = 0 even when collisionCount = 0.
Do not demand or assume such a vacuum certificate. Prove the empty event
carrier and zero count directly; use the physical extractor only in the
positive-event branch, as the existing raw-trajectory bound already does.

The initial general input may retain positive diameter, an actual
admissible exact-free-flight trajectory regular on a finite horizon, and
an explicit absence of collisions crossing from S to its complement on
the chosen window. Derive restricted physical laws and the finite event
carrier. Do not assume its enumeration, reduction, dynamics certificate,
count bound or a governing-oracle soundness premise.

## Milestones

1. Define the retained phase path on the exact finite subset carrier.
   Prove its position, incoming-velocity and outgoing-reflection laws.
   Outside-only collisions must not split genuine retained free flights.
2. Construct a genuine event equivalence, preserving unordered physical
   particle pairs and absolute event times. In the positive-event branch,
   establish its finite physical trajectory representation with an explicit
   clock-offset equation; discharge empty carriers directly as above.
   Existing artificial affine endcaps may be used only with their precise
   source-to-implementation clock bridge. The first artificial event can
   be at local time 1 even when its source event is at absolute time 0:
   use a signed REAL clock offset, and state the trajectory comparison
   only on its justified observation interval. Do not require a
   nonnegative offset or equality on artificial endcaps.
3. Apply the proved physical BFK theorem to derive
   `bFKCollisionBound S.card`, then the existing extended-bound corollary.
   Establish closed/open/half-open window wrappers with exact endpoint
   accounting suitable for a later partition argument.
   This is a numerical window inequality, not a claim that the unmodified
   restricted path satisfies a global E-certificate or GlobalCollisionBound.
   Isolation only on the window cannot give those global properties.
   Use `bFKCollisionBound_le_extendedCollisionBound` when S.card is at
   least two, and discharge the zero/singleton cases by empty events.
4. Specialize to an actual E certificate. Discharge finite-horizon
   regularity from the existing pointwise theorem; retain only the genuine
   subsystem isolation hypothesis rather than an unnecessary AE premise.
5. Prove independence of the finite-label enumeration and test empty and
   singleton subsets, empty windows, no internal collisions, time-zero
   collisions, both window endpoints and intervening outside-only events.
   A degenerate closed interval Icc a a can contain a collision at a;
   unlike its open and half-open variants, it is not an empty event window.

## Existing proved interfaces

Source target: locked-paper Definition 3.7, Appendix A and Proposition
15.2 on printed page 179, including Footnote 17. The Section-15 owner
constructs the active sets and shrunken windows and proves their physical
isolation. This worker supplies the general restriction theorem they use.
The optional-reflection BFK theorem does not require a subsystem to collide
at every pre-collisional contact; do not impose an unnecessary E-governing
certificate on the general restriction endpoint.

Read the exact signatures before using them:

- `RegularTrajectoryOn` and `FreeFlightTrajectory`;
- `BFK.exists_physicalFiniteTrajectory_of_regular`;
- `BFK.PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound`;
- `ExtendedDynamicsCertificate.regularTrajectoryOn`;
- `ExtendedDynamicsCertificate.satisfiesBFKCollisionBound` and
  `ExtendedDynamicsCertificate.satisfiesExtendedCollisionBound` in
  AlexanderExtendedLocalFiniteness.

The last two bounds already exist pointwise. Do not allocate or re-prove
them as though they were missing. The new work is the arbitrary subset and
window restriction, with physical event correspondence and exact clocks.

## Ownership and non-goals

Own new `BFKSubsystem*` and `AlexanderSubsystem*` modules. Do not change
governing-rule definitions. Do not implement Section 15's active-particle
partition, transversal closures, molecule counting or Proposition 15.2.
Those belong to the separate Section-15 task. Root owns Definition 7.5
head-removal and physical prescription integration. Other workers retain
Sections 10--13 and class-counting ownership.

The atom/particle original-cap discrepancy and first-band source contract
are NOT resolved by this task. Do not infer an all-history oracle from
positive-band observation reductions, or ambient prescribed-rule agreement
from a word parse or a bare atom-incidence submolecule.

## Verification and delivery

If sharing the current host, serialize compiler and Lake activity with
the advisory lock `/private/tmp/boltzmann-lean-compiler.lock`. Do not launch
another large parallel build while the integration verification owns it.
Read-only source design and work in an independently provisioned worker
environment do not contend for this local compiler lock.

Keep English source/status records, literal source mapping, exact-once
public declarations in both registries, source hashes and the axiom audit.
Strictly compile every touched production file with trust zero, warnings
as errors and autoImplicit false; run unchanged full verification. No sorry,
admit, project axiom, unsafe, native_decide, partial or implemented_by.
Deliver the branch and exact SHA, theorem signatures, verified receipts and
any remaining hypotheses. A conditional restriction theorem is not a proof
that an arbitrary Section-15 active set satisfies its isolation premise.
