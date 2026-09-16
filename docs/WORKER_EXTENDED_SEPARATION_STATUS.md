# Extended separation worker status

## Outcome and scope

Worktree: `boltzmann-worker-extended-separation`.
Branch: `worker/extended-separation-eo`.
Base: `220ecc990bd5514155b63e835ba1158b2b93026d` (C439).

The mandatory universal finite-horizon statement is false for the existing
certificate. Finiteness of actual collision times does not exclude a collision
coinciding with another pair's outward contact. The worker follows the
handoff's representation-obstruction return contract, rather than changing
the core definitions, weakening the non-strict inequality, or assuming the
desired result. The requested AE theorem and the AE non-overlap corollary
remain open. A singular counterexample does not refute either AE assertion.

## Concrete obstruction

Diameter is one, dimension is two, and there are three original particle
labels. Along a fixed unit axis, positions at time zero are `(0,1,2)` and
the incoming velocities are `(1,0,1/2)`. Only pair `(0,1)` is pre-collisional.
That pair collides at zero, and the outgoing velocities are `(0,1,1/2)`.
For positive times the positions are `(0,1+t,2+t/2)`.

The initial state belongs to the original non-strict `D_N`. At time one,
pair `(1,2)` has distance `1/2`. There is exactly one collision, at zero;
all bounded closed horizons have finite collision sets. The contact of pair
`(1,2)` at zero has positive incoming radial coefficient, so the exact E-gate
does not enable it. The collision of the other pair reverses its subsequent
radial motion. At time four it leaves the overlapping region without an
incoming collision. All path values at the event are the original incoming
values, and the elastic update is only the outgoing right limit.

The source audit also gives a positive-time variant, starting from an
overlapping configuration. That variant is explanatory mathematics, not an
additional Lean counterexample.

## Checked certificate and refutation declarations

All names below are in `Boltzmann.HardSphere`.
`ExtendedSeparationCounterexample.lean` contains:

- `extendedSeparationCounterexampleInitial`
- `extendedSeparationCounterexampleTrajectory`
- `extendedSeparationCounterexample_admissible`
- `extendedSeparationCounterexample_collision`
- `extendedSeparationCounterexample_collisionTimes`
- `extendedSeparationCounterexample_precollisional_iff`
- `extendedSeparationCounterexample_initial_nonoverlap`
- `extendedSeparationCounterexample_distance_one`
- `extendedSeparationCounterexample_finiteCollisions`
- `extendedSeparationCounterexampleCertificate`
- `extendedSeparationCounterexample_not_preserved`
- `extendedSeparationCounterexample_not_nonoverlap_one`

`ExtendedSeparationObstruction.lean` contains:

- `exists_regular_extendedCertificate_not_preserved`: packages the actual
  certificate, membership of the initial state in `D_N`, regularity on
  every bounded closed horizon, failure of separation, and failure of
  non-overlap at time one.
- `not_extendedSeparation_from_finite_horizon`: formally negates the exact
  proposed finite-horizon implication, using the original Euclidean distance
  and non-strict inequalities, already for diameter one and dimension two.

`ExtendedSeparationFreeFlightGerm.lean` contains
`originalFreeFlightAt_of_eventuallyEq_freeTransport`. It derives the actual
pointwise equation (1.3) from a relative affine neighborhood, including the
query itself. This proves the counterexample's non-colliding particles obey
the certificate's derivative field, including the bystander at time zero.

## Safe independent prerequisites

The following declarations are in `Boltzmann.HardSphere` in
`Boltzmann/HardSphere/ExtendedSeparationFreeFlight.lean`:

- `PostcollisionalAtNormal.freeTransport_separated`: projection onto the
  exact unit normal proves the non-strict distance bound for every
  nonnegative elapsed time.
- `CollisionAtPair.outgoing_freeTransport_separated`: the actual elastic
  law derives the required outgoing radial sign.
- `ParticleFreeFlightOn.position_eq_from_outgoing`: position continuity
  extends the free-flight equation to both endpoints and the true right
  limit identifies its velocity; the incoming boundary value is retained.
- `ExtendedDynamicsCertificate.separated_after_pairCollision`: the actual
  colliding pair remains separated on the following closed interval whose
  interior has no collision. The free-flight equation is derived from the
  original certificate. There is no assumption of a barrier inequality or
  per-interval separation conclusion.

These results apply in every dimension and to every finite carrier admitted
by the unchanged certificate; they impose no dimension upper bound. They do
not propagate the bound for other pairs in contact at the left endpoint.

## Remaining-premise audit

No BFK theorem, Alexander theorem, E/T conclusion, project axiom, or
separation hypothesis is used to construct the counterexample or prove the
local lemmas. Standard Lean logical axioms are audited separately.

The existing `Proposition45AlexanderRegularityInput` provides one null set
for every bounded horizon of the same selected trajectories. Its finiteness
fields do not supply the missing uniform exclusion of the collision/contact
degeneracy above. Its fixed-time nullity fields cannot be unioned over all
real times. No conclusion for every initial state is inferred from an AE
input, and no total-realization inconsistency is used to prove a dynamics
claim.

A sufficient geometric repair would exclude a third-particle contact
involving either participant of every actual collision. An AE route must
independently justify such regularity for the same trajectories outside one
null set, or prove a suitable weaker geometric condition. This condition is
reported as an unresolved source/interface obligation, not added as a field
that assumes separation. The unchanged universal finite-count-only statement
cannot be recovered by an AE input.

The optional E/O bridge is not claimed: the original
`OriginalHardSphereTrajectory.contact_is_collision` field requires more
than non-overlap, including at an initially separating contact.

## Source map and frozen inputs

See [the complete source and representation audit](WORKER_EXTENDED_SEPARATION_SOURCE_AUDIT.md)
for Definitions 1.1 (pp. 3-4), 3.7 (p. 27), 3.15 (pp. 29-30), 4.1 and
Remark 4.2/Proposition 4.5 (p. 35), the exception convention (p. 5), and
the complete Proposition 4.5 proof (pp. 186-188).

Locked PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.

Unchanged core source SHA256 values:

| Module under `Boltzmann/HardSphere` | SHA256 |
| --- | --- |
| `ExtendedDynamics.lean` | `02c67765fb97f52a4cbed0327bac1532f7e45cb1a7cdf5e3adbee0f87de534dd` |
| `ModifiedDynamics.lean` | `1430bbeb7685c36304a73f8b1f1bdcd117025aeb08ab1949a159f26c30d8646d` |
| `Trajectory.lean` | `356e74f5d825df963c90a090fc03e48e9fab8b1c26569db7a629f2dd8a2b4123` |
| `RegularTrajectory.lean` | `d7704ac3e706ea4b9c258ae6517817ae469d197d11c5c3dd6dde7d7660335566` |
| `Proposition45.lean` | `d60fc970918429b39bb5c2bc8e643d09d5e97d99ab754981cc72bb34465dc839` |
| `OriginalFlow.lean` | `96f538cee597af89f4cad39fe68b61bc497a055123d37da9992815eeb0492c2d` |

## Verification

All four new Lean modules have completed strict compilation with exit code
`0`, using `lake env lean --trust=0 -DwarningAsError=true
-DautoImplicit=false` and default compiler resources. Every process was
reaped to completion. No resource limits were raised.

The two registries contain each of the 19 new public declarations exactly
once. The four new module imports were generated with
`python3 scripts/generate_imports.py`; generated files were staged before
starting `scripts/verify.sh`.

Final verification completed on 2026-09-16:

- Strict compilation of each of the four new modules: exit `0`.
- Strict compilation of the generated `Boltzmann.lean`, with the same
  `--trust=0`, warning-as-error and explicit-implicit settings: exit `0`.
- `scripts/AxiomAudit.lean` was strictly compiled by `check_axioms.py`:
  exit `0`; all 14,189 audited declarations use only `Classical.choice`,
  `Quot.sound`, and `propext`.
- `bash scripts/verify.sh`: process reaped with exit `0`; all ten stages
  passed. The examples stage explicitly skipped the absent
  `Boltzmann/Examples.lean` target, as specified by the existing script.
- The full build succeeded. Generated imports cover 2,051 modules; the trust
  audit checked 2,052 Lean files; the blueprint check resolved 16,342
  declarations. Layer, English-documentation, link, and generated/dependency
  cleanliness checks all passed.
- `git diff --cached --check`: exit `0`.

Local verification logs are in ignored
`tmp/extended-separation/verify.log`,
`tmp/extended-separation/strict-umbrella.log`, and
`tmp/extended-separation/free-flight-build.log`. The umbrella strict log is
empty because that successful command emitted no diagnostics. Exit codes
above come from completed processes, not from partial log tails.

Only the four owned `ExtendedSeparation` modules, this status document, the
source audit, append-only declaration registration and the generated umbrella
are included. Core definitions, main, other workers, and shared ledgers are
unchanged. This is an obstruction/prerequisite checkpoint, not a claim that
the original mandatory separation and AE objectives have been proved.
