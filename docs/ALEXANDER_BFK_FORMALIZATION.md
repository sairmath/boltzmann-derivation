# Alexander and BFK source formalization

## Source lock and scope

This work starts from `origin/main` at
`35e1d17d1ff34a1fbec008ca26fa65dc4ad6ed8e` in the isolated branch
`milestone/formalize-alexander-bfk-inputs`. The source files supplied by the
user are retained verbatim, including their unresolved cross-reference
macros and the original trailing space on `latex/BFK.tex` line 120. The
source-only whitespace diagnostic for that line is retained deliberately
to preserve the supplied SHA-256; it is not a Lean-source whitespace issue.

During the final remote check, `origin/main` had advanced to
`0bff1e4743fd2863175ad69bbc8b97fe1dc40a3d`. This isolated milestone retains
its original `35e1d17` base; the parallel main-line work is neither rebased
into this branch nor overwritten. Verification results refer to this
milestone tree, not to an unperformed integration with the newer main.

| Source | SHA-256 |
|---|---|
| `latex/Alexander.tex` | `d058c79054d85f4d45002d0a37ef5f10b1ef197dbfd843ba275b243c882ee7e4` |
| `latex/BFK.tex` | `53cbb51546c2a5deed1e99f7170306964872f15af72d430369a51bf813335163` |
| Deng--Hani--Ma, arXiv:2408.07818v3 | `61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed` |

The locked-paper review covers Definition 1.1 and Proposition 1.2,
Definitions 3.7--3.8 and 3.15, Definitions 4.1 and 4.3, Proposition 4.5,
Appendix A, and the collision bound used in Proposition 15.2. Reference [1]
is Alexander's 1975 Berkeley thesis, *The infinite hard sphere system*;
reference [15] is Burago--Ferleger--Kononenko, *Uniform Estimates on the
Number of Collisions in Semi-Dispersing Billiards*, Annals of Mathematics
147 (1998), 695--708. The new LaTeX files are supplied proof texts for the
needed inputs, not verbatim transcriptions of those publications.

The new BFK development concerns equal-mass, equal-diameter hard spheres
in Euclidean space. It makes no torus, arbitrary Riemannian billiard,
unequal-mass, or unequal-radius claim. Its dimension-independent estimates
also apply in the paper's standing range `2 <= d`.

## BFK proof architecture

1. `BFKNondegeneracy` realizes the configuration carrier as the Euclidean
   `PiLp 2` product. Connected-component contraction proves the common
   cylinder-intersection estimate and supplies strict-interior comparison
   points at distance at most `4 N sqrt(N)` times the maximal cylinder
   distance.
2. `BFKHardSphereReflection` identifies the actual pair update with a
   configuration-space reflection. The unit normal has coordinates
   `omega / sqrt(2)` and `-omega / sqrt(2)` at the two distinct labels.
   Support, strict support, norm preservation, and pair reversal are proved.
3. `BFKReflectionLength` proves the exact telescoping radial-jump identity
   and the path-length comparison. `BFKTriangleExcess` proves the
   closed-segment excess estimate with coefficient `(1 + C)^2`, including
   coincident endpoints and endpoint comparison points.
4. `BFKFiniteTrajectory` retains actual positions, velocities, positive
   free-flight lengths, contact normals, pair updates, and nontrivial
   velocity changes. Its word uses `Sym2 (Fin N)`, not ordered pairs.
   Consecutive word slices are realized by actual physical subpaths.
5. `BFKCollisionBlocks`, `BFKPathShortcuts`, and
   `BFKFiniteCollisionBound` extract ordered encounters from complete
   blocks and prove the sum-excess inequality on the original path.
   The coefficient bounds the number of complete block pairs.
6. `BFKCollisionInduction` closes the induction on the actual unordered
   alphabet. It keeps the necessary incomplete-block and final-suffix
   terms: `A(0) = 0`, `A(k+1) = (2 T + 2) (A(k) + 1)`.
7. `BFKCollisionNumerics` compares that recurrence, with `T = 32 N^3`
   and at most `choose N 2` labels, to the existing exact real-rpow
   expression `bFKCollisionBound N`.
8. `BFKTrajectoryNormalization` derives conservation of speed and scales
   actual positive-diameter paths to diameter one and unit speed. It
   preserves the collision count and every unordered word entry.
9. `BFKRawTrajectoryExtraction` constructs these physical data from the
   existing Definition 3.7 collision-time carrier, its actual sorted times,
   contact laws, and free-flight intervals. It handles a time-zero event by
   an explicitly synthetic incoming edge without changing any counted
   event. `BFKRawCollisionBound` proves the finite-horizon bound and, using
   `BFKCollisionSet`, genuine global finiteness from uniform horizon bounds.
10. `BFKOriginalTrajectory` derives the missing incoming sign in Definition
    1.1 from nonoverlap on the actual outgoing affine interval. Together
    with no simultaneous collisions, this gives the exact Definition 3.7
    bridge and the original collision-carrier bound.

The source-facing BFK capstones are:

- `BFK.PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound`:
  actual finite physical data and `0 < epsilon`; no speed, nonoverlap,
  numerical count, or dimensional lower-bound premise.
- `RegularTrajectoryOn.collisionCount_le_bFKCollisionBound`:
  an existing finite regular horizon, `0 < epsilon`, and the exact
  `FreeFlightTrajectory` law.
- `satisfiesBFKCollisionBound_of_freeFlight_regular`:
  `0 < epsilon`, exact free flight, and regularity on every finite horizon.
- `OriginalHardSphereTrajectory.originalGlobalCollisionBound_bFK`:
  an actual Definition 1.1 trajectory, `0 < epsilon`,
  `NoSimultaneousCollisions`, and finiteness of the original collision set
  on every finite horizon. The incoming sign is proved, not an input.

All names in this record are relative to `Boltzmann.HardSphere` unless
already fully qualified. Finite-horizon regularity is not conflated with
the weaker statement that the collision set is discrete. The finite-path
theorem also excludes an infinite sequential collision list without a
nonaccumulation assumption, through
`BFK.not_nonempty_infiniteCollisionSequence`.

No graph-completeness premise, common-intersection witness, count estimate,
or segment/cardinality identification is added to the physical path
certificate. Optional non-reflecting contacts and initial overlaps are
permitted. A counted collision must change velocity; unchanged grazing
contacts cannot artificially increase the count. Positive flight durations
exclude simultaneous counted events.

### Corrections to the supplied BFK sketch

The strict sentence in Lemma 2 is false for an arbitrary common-intersection
point: a single reflection can have equality when the comparison point is
the reflection point. `one_reflection_at_comparison_point_has_equality`
records this exact boundary case. The counting proof instead constructs a
point in the strict common interior and proves strict incoming incidence
from the actual velocity change. This supplies the strict inequality the
counting proof really needs, without an assumed equality-case exclusion.

The printed final recurrence has a zero empty-alphabet base but multiplies
the previous bound without the needed successor offset. Fixed blocks of
length `B + 1` repair that issue. The resulting proved recurrence still
fits below the paper's numerical bound. The triangle-excess proof also
uses distance to the closed segment throughout, avoiding a hidden assumption
that the projection to its supporting line lies between its endpoints.

## Alexander geometry and regular-domain interface

`AlexanderExceptionalSet` proves null-set pullback for chronological finite
words, rational checkpoints, arbitrary state-dependent choices of those
words, and countable local branch covers. It separately proves actual
configuration contact-boundary nullity and free-transport volume
preservation. It does not assume that a varying-normal collision branch
preserves volume merely because the fixed-normal collision map does.

`AlexanderLinearBadSet` proves the actual simultaneous-contact initial set
is null, with an existential real contact time. The proof uses finite
quadratic root sets, compact-time projections for measurability, Fubini,
and the actual particle-coordinate product measure. Distinct unordered
pairs include both shared-particle and disjoint-particle cases.

`AlexanderGrazingBadSet` proves nullity of actual real-time grazing,
including the zero-relative-velocity contact case. `AlexanderFirstEvent`
combines initial contact, simultaneous contact, and grazing into one null
set. Outside it, the actual positive inward-contact candidate set is finite
and either empty or has a unique earliest time and unordered pair with
strictly negative incoming coefficient.

`AlexanderOneCollision` uses the explicit smaller quadratic root and its
configuration-dependent normal in the existing phase collision map.
`AlexanderOneCollisionInverse` proves the actual time-reversal inverse,
both inverse identities, the exact image domain, openness, and smoothness.
The two maps are not replaced by arbitrary measure-preserving surrogates.

`AlexanderOneCollisionNullPullback` proves nonsingularity of these actual
local branches using the differentiable null-image theorem applied to the
explicit inverse. It retains both domains and proves the exact preimage
carrier identity. The concrete free-flight and single-collision maps then
instantiate the rational-word exceptional-set theorem without any
measure-preservation premise. This is a null-set result, distinct from the
stronger determinant-one and volume-preservation obligations.

The supplied Alexander sketch's initial exceptional set is made explicit
as the union of initial contact, real-time multiple contact and real-time
grazing sets. All three nullity arguments are proved. Its displayed local
maps are used only on their true source and inverse domains, not promoted
to globally bijective collision maps. Similarly, local determinant one
does not make the global E-map injective: Proposition 4.5(4) concerns the
fiber-summing transfer operator and needs a measurable branch partition.

`AlexanderCollisionTimeDifferential` differentiates the actual contact
equation. Its denominator is the strictly incoming normal relative
velocity. `AlexanderSaltationDeterminant` and `AlexanderBlockDeterminant`
provide rank-one and block determinant identities.
`AlexanderOneCollisionJacobian` then computes the derivative of the actual
varying-time, varying-normal branch. Removing two determinant-one flight
shears gives a lower-triangular map with two physical reflections on the
diagonal, proving determinant `+1`. `AlexanderOneCollisionVolume` applies
the finite-dimensional change-of-variables theorem on the exact open
domain and proves volume preservation onto the actual inverse domain.

`BFKPhysicalTrajectoryExtension` constructs actual free-flight seeds and
appends a specified strict incoming reflection while preserving every old
event. `AlexanderFiniteTrajectory` reconstructs global raw trajectories by
finite ramp and strict-step sums. It proves incoming values at the exact
event times, continuous positions, left-continuous velocities, the exact
finite collision carrier, particle-local free flight, admissibility, and
an unrestricted straight final tail. The constructor does not assert that
the input events obey a particular governing gate.

`AlexanderInitialSeed`, `AlexanderEnabledFirstEvent`,
`AlexanderEnabledExtension`, and `AlexanderRegularAppend` construct the
actual governing-rule history. The next event is the least enabled inward
contact on the current affine tail, not necessarily its first geometric
contact. Disabled overlaps are retained. A contact-free rational checkpoint
is produced after the genuine reflection, and the actual local branch
preserves membership in the concrete conull restart set.
`AlexanderFiniteTrajectoryPointwise` proves the source pointwise equation,
including time zero and events involving only other particles.
`AlexanderGlobalConstruction` uses the proved BFK bound to terminate actual
physical extensions and builds a global Definition 3.15 certificate off
the single explicit null set. The certificate is globally nongrazing and
has the proved numerical collision bound; neither is a replacement premise.

The existing total-certified E-realization interface has a genuine
obstruction: it requests a certificate even at a stationary grazing
contact. For two or more particles, the governing gate then demands a
collision although no admissible velocity jump can occur. The theorems
`not_nonempty_extendedDynamicsCertificate_of_equalVelocity_contact` and
`not_nonempty_extendedDynamicsRealization_of_two_le` prove the obstruction.

`AlexanderRegularRealization` therefore provides certificates and uniqueness
only outside an explicit null exceptional set. Arbitrary raw extensions on
that set agree almost everywhere as whole trajectories. The new interface
is proved equivalent to the existing almost-everywhere well-definedness
statement; that interface equivalence alone is not an existence proof.
`AlexanderModifiedCollisionCrossing` and `AlexanderModifiedUniqueness`
prove uniqueness against arbitrary source certificates, without a
finite-horizon assumption on the comparison path. The supremum of agreed
incoming prefixes is closed using left continuity, then extended through
actual events and disabled nongrazing contacts.
`AlexanderWellDefinedness` combines this uniqueness with the actual
construction to prove `modifiedDynamicsWellDefinedAE_of_dimension_diameter`
and the exact `proposition45Part1Claim_of_context`. It constructs the
regular-domain realization and derives every good certificate's BFK bound
and finite-horizon regularity. Existing downstream consumers of the old
total interface have not been silently changed.

`AlexanderFiniteRationalRepresentation` proves that every actual finite
physical trajectory at every fixed observation time is a genuine rational
collision-branch word followed by free transport. At an event time the
final flight reaches the incoming value and does not apply that event's
reflection early. `AlexanderFixedTimeNullity` identifies arbitrary good
source certificates with the constructed physical trajectory using proved
uniqueness, obtains this actual branch representation, and proves null-set
pullback and fixed-time collision nullity for the selected regular flow.
The fixed time precedes the measure quantifier. No uncountable union over
event times, supplied branch cover, or governing-rule measurability premise
is used. No global measurable-map claim for arbitrary governing rules is
inferred from null-set pullback alone.

## Remaining integration obligations

This record distinguishes proved finite-path geometry from existence of
flows. The full external inputs are not declared discharged merely because
their helper statements are now present. In particular, the following need
separate proofs or exact integration:

- A measurable partition into actual injective global-flow branches and
  the fiber-summing transfer-operator integral identity. The actual
  countable representation, fixed-time nullity, single-collision Jacobian,
  local volume preservation, inverse and null-set transport are proved.
- Ordinary-flow and modified-flow consumers, including the separate
  Definition 1.1 collision convention, the source flow/semigroup and
  transfer-operator statements, and the collision-quotient smooth atlas.
- Migration away from the impossible total-certified E-realization
  interface wherever a nonvacuous almost-everywhere result is required.

The exact remaining original-flow target is
`OriginalHardSphereRegularityInput.certificate`, whose
`OriginalHardSphereFlowCertificate` must supply a closed null exceptional
set in the nonoverlap carrier, a measurable equivalence on its regular
subtype at every time, the semigroup and measure-preservation laws, actual
Definition 1.1 trajectories, their uniqueness, and the collision bound.
The new modified-trajectory certificate is not identified with that
stronger flow certificate.

For Definition 4.3, the existing context explicitly contains a
`SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle`.
`Definition43ReductionRelationSemanticallySound` remains a separate
obligation: uniqueness for the oracle's supplied relation does not prove
that it is the paper's actual C-reduction. The new existence theorem works
for the exact gate supplied by this context and does not discharge that
independent molecule-semantic obligation. The source cluster-size and
recollision conclusions, as well as a measurable global branch partition
for the transfer operator, must not be inferred from existence alone.

Neither complete Proposition 1.2 nor complete Proposition 4.5 is frozen by
this record. No Section 12, Proposition 7.2, or parallel-work ownership file
is part of this change.

## Verification and handoff

### Exact assumption boundary

| Result | Explicit assumptions and carriers |
|---|---|
| Physical finite BFK bound | `N d : Nat`, `0 < epsilon`, actual `PhysicalFiniteTrajectory N d epsilon`; positive flights, unit oriented contact normals, distinct labels, the real pair reflection law and nonzero velocity jumps are retained in that data. No collision-count premise or nonoverlap premise is used. |
| Raw-trajectory BFK bridge | Positive diameter, exact free flight, and a `RegularTrajectoryOn` witness on every bounded horizon. This bridge alone does not turn discreteness into local finiteness. |
| Constructed global modified trajectory | `2 <= d`, `0 < epsilon`, the exact `ModifiedGoverningProperty`, and an initial point outside `alexanderDynamicalExceptionalSet`. The null set is constructed and independent of the governing property; existence, global nongrazing and the BFK bound are conclusions. |
| AE modified well-definedness and fixed-time nullity | `2 <= d`, positive diameter, the exact supplied governing property, and a fixed nonnegative observation time for the nullity result. There is no existence, uniqueness, collision-count, branch-cover or measurability premise. |
| Actual one-collision volume preservation | Positive diameter, distinct ordered labels, the explicit branch and its exact open source domain; the codomain measure is restricted to the proved inverse domain. The branch differentiates its own contact time and normal. |

All spatial carriers are Euclidean. No torus conclusion, complete
Alexander-thesis formalization, collision-quotient smooth atlas, or full
Proposition 1.2/4.5 conclusion is implied by the local-volume theorem.
The [declaration inventory](ALEXANDER_BFK_DECLARATIONS.md) records each
source hash and links every explicit public signature.

All 51 task-owned Lean modules passed per-file compilation with
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`.
They also passed individual Lake builds in import order; the recorded
module hashes were rechecked against all final source files without any
mismatch. All 427 explicit public declarations occur exactly once in both
the blueprint and axiom audit.

The unchanged `./scripts/verify.sh` completed successfully with exit code
zero (235.732 seconds):

| Gate | Result |
|---|---|
| Full build | Passed, 10,096 build jobs |
| Generated umbrella | Passed, 1,440 modules |
| Incomplete-proof and trust scan | Passed, 1,441 Lean files |
| Import layers and acyclicity | Passed, 1,440 modules and 3,004 internal edges |
| Trust-zero public axiom audit | Passed, 9,652 declarations; only `Classical.choice`, `Quot.sound`, `propext` |
| English documentation | Passed |
| Documentation links | Passed |
| Blueprint declarations | Passed, 11,805 declarations |
| Explicit examples | No `Boltzmann/Examples.lean` exists; the script's documented skip applies |
| Generated/dependency cleanliness | Passed |

The [complete captured verification log](ALEXANDER_BFK_VERIFY.log) has
SHA-256 `ae40211c77cb0f5dd10bed39389057a4b4f5ba3827e17be2b40f5bc8aca94538`.
The [file SHA-256 manifest](ALEXANDER_BFK_SHA256.txt) covers every changed
file except the manifest itself. The evidence-only documentation additions
are checked again for English, links and hash consistency before commit;
no Lean source is changed after the successful gate.

Author and committer identities are both
`sairmath <math@sair.foundation>`. This is a verified partial source-input
milestone, not a claim that both supplied proof texts, full Proposition
1.2, or full Proposition 4.5 have been discharged.
