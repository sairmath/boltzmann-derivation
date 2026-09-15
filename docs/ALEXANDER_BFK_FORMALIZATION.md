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

## Continuation: separation, original trajectories, and E-flow restart

The continuation starts from the verified and pushed checkpoint
`32336f6a86081ea1e060c7a6ec2e807b591b4be8` on the same isolated branch.
The supplied LaTeX files and locked v3 PDF retain their source hashes.
The source review rereads Definition 1.1 and Proposition 1.2 (pages 3--4),
Definition 4.1, Remark 4.2 and Proposition 4.5 (page 35, also visually
checked), the complete relevant Appendix A proof (pages 186--188), and the
complete supplied `Alexander.tex`. No parallel main-line work is imported.

`AlexanderContactRegularity` strengthens the actual construction invariant
with unique geometric contact pairs, not merely unique velocity jumps.
The contact-free seed proves the new prefix field. Actual closed-prefix
equality, affine restart bad-set exclusion, and the postcollision gap
preserve it through each append. The entire real-time final tail is
covered by the multiple-contact exceptional-set exclusion. The stronger
global existence theorem returns this invariant alongside nongrazing and
the BFK bound; the old existence signatures remain compatible wrappers.

`AlexanderExtendedSeparation` proves Remark 4.2 for every E-certificate
whose initial state lies outside the explicit constructed exceptional set.
An actual collision uses its real outgoing affine germ and reflection
sign reversal. At a noncollision contact the constant-true E-gate forces
strict outward normal velocity. Geometric pair uniqueness covers both
orientations and prevents a different simultaneous contact from being
silently ignored. `AlexanderSeparationContinuation` propagates the local
boundary inequality by continuous induction. Thus once an actual pair
has distance at least the positive diameter, it stays separated at every
later time; initial nonoverlap implies global nonoverlap. Separation is a
conclusion, not a new certificate field.

`AlexanderOriginalTrajectory` uses that nonoverlap result to prove the
literal Definition 1.1 contact trigger. At time zero the explicit good set
excludes contact. At positive time a noncollision contact would be a
differentiable local minimum of squared pair distance, contradicting the
constructed nongrazing condition. Actual event-pair uniqueness and the
positive-diameter normal equation identify the exact ordered collision.
The resulting original trajectories retain incoming values, the pointwise
free-flight equation, no simultaneous original collisions, and the BFK
bound on the actual original collision carrier. This is not yet an
original measurable flow or uniqueness against every possible original
trajectory.

`AlexanderExtendedTimeShift` constructs an actual E-certificate restarted
at any nonnegative time, including an incoming collision state. Left
continuity proves that an event's velocity discontinuity is not lost when
it becomes the new time-zero endpoint. The pointwise within-derivative law
and genuine free-flight pieces are transported explicitly. There is no
same-rule time-shift claim for arbitrary history-dependent governing gates.

`AlexanderExtendedSemigroup` distinguishes two regular representatives.
For the original explicit exceptional-set construction, the E-flow law
holds almost everywhere for each fixed restart time, simultaneously for
all later observation times. Its exceptional set removes initial contacts
and must not be asserted invariant at collision times. Separately, the
constant-true E-gate proves nongrazing for every existing E-certificate;
existence therefore implies uniqueness. The exact well-defined-state set
is forward invariant by actual restart certificates. Its selected flow,
extended stationarily on its null complement, satisfies the raw semigroup
law for every state and every two nonnegative times. No physical
certificate is supplied on that complement. Measurability, invertibility,
volume preservation, and the operator law do not follow merely from this
raw semigroup theorem. The paper explicitly does not assert a semigroup
law for general T-dynamics.

`AlexanderRegularFibers` proves that every concrete rational branch word
is injective on its exact chronological domain and that each fiber of the
original computational modified-flow representative is countable. Its
physical representation supplies the countable cover; the exceptional
stationary fallback contributes at most the target point. This holds for
each exact governing rule without assuming that its state-dependent
choice is measurable. It does not assert global E-map injectivity,
measurable branch partition, or integral preservation. In particular,
fiber countability is not transferred to a different representative merely
from almost-everywhere equality.

`AlexanderRegularTransfer` defines the exact nonnegative fiber-summing
operator for a regular realization's explicit raw flow, without the
impossible old total-certified interface. A genuine equivalence sends each
preimage of a composition to its actual intermediate state and its
preimage under the first map. ENNReal sigma summation then proves the
nonnegative operator semigroup for the invariant E-representative,
retaining every distinct preimage. This proves neither signed summability
nor the integral identity, and makes no operator-equality claim between
representatives based solely on almost-everywhere equality of their maps.

## Remaining integration obligations

This record distinguishes proved finite-path geometry from existence of
flows. The full external inputs are not declared discharged merely because
their helper statements are now present. In particular, the following need
separate proofs or exact integration:

- A measurable partition into actual injective global-flow branches and
  the fiber-summing transfer-operator integral identity. The actual
  countable representation, fixed-time nullity, single-collision Jacobian,
  local volume preservation, inverse and null-set transport are proved.
- The full original measurable flow, arbitrary-original-trajectory
  uniqueness, the transfer-operator statements, and the collision-quotient
  smooth atlas. The actual Definition 1.1 trajectory bridge and the raw
  E-semigroup are now separate proved steps, not these stronger claims.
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

### Next exact proof obligations

The next measurable-partition step is recognition of actual E-events, not
an arbitrary selection from the rational-word cover. `oneCollisionDomain`
checks only the chosen pair; by itself it permits words that skip an
earlier enabled collision of another pair. Source uniqueness does not turn
this larger relation into the E-flow graph. A finite Borel test should
characterize a strictly incoming affine contact by positive relative speed
squared, positive discriminant, and equality with `oneCollisionTime`, then
compare these roots over the finite canonical unordered-pair carrier.
Compose genuinely recognized steps, prove actual prefix realization, and
disjointify the resulting Borel observation branches. At a collision
observation time, only events strictly before that time may be reflected.

There is a separate summability interface boundary. A countable measurable
injective volume-preserving branch partition and an integrable signed input
imply almost-everywhere fiber summability, not summability at every target.
The old `ModifiedFlowFiberSummable` and associated L1 witnesses demand the
latter. As a dependency counterexample (not an E-dynamics counterexample),
fractional-part transport on the real line has translation branches
`[n,n+1)`, while the integrable function equal to one on the integers and
zero elsewhere has a divergent fiber series at zero. Closing that interface
therefore requires actual finite E fibers, or an explicit source-justified
AE-operator migration; countability alone is insufficient. A concrete
finite-fiber route is unique backward reconstruction from an endpoint and
a collision-label word whose length is bounded by the proved BFK theorem.
The newly added exact-well-defined representative does not yet have an
all-state BFK theorem on its additional certified states, so this bound
must not be transferred from the computational representative by AE
equality alone.

## Verification and handoff

### Exact assumption boundary

| Result | Explicit assumptions and carriers |
|---|---|
| Physical finite BFK bound | `N d : Nat`, `0 < epsilon`, actual `PhysicalFiniteTrajectory N d epsilon`; positive flights, unit oriented contact normals, distinct labels, the real pair reflection law and nonzero velocity jumps are retained in that data. No collision-count premise or nonoverlap premise is used. |
| Raw-trajectory BFK bridge | Positive diameter, exact free flight, and a `RegularTrajectoryOn` witness on every bounded horizon. This bridge alone does not turn discreteness into local finiteness. |
| Constructed global modified trajectory | `2 <= d`, `0 < epsilon`, the exact `ModifiedGoverningProperty`, and an initial point outside `alexanderDynamicalExceptionalSet`. The null set is constructed and independent of the governing property; existence, global nongrazing and the BFK bound are conclusions. |
| AE modified well-definedness and fixed-time nullity | `2 <= d`, positive diameter, the exact supplied governing property, and a fixed nonnegative observation time for the nullity result. There is no existence, uniqueness, collision-count, branch-cover or measurability premise. |
| Actual one-collision volume preservation | Positive diameter, distinct ordered labels, the explicit branch and its exact open source domain; the codomain measure is restricted to the proved inverse domain. The branch differentiates its own contact time and normal. |
| One-way E separation | An actual `ExtendedDynamicsCertificate`, an initial point outside the explicit dynamical exceptional set, a distinct pair, and ordered nonnegative times. Separation at the first time implies separation at the second. Initial nonoverlap is required only for the nonoverlap corollary. |
| AE original trajectory existence | Only `2 <= d` and positive diameter; initial states are measured by volume restricted to the literal `nonoverlapSet`. An actual `OriginalHardSphereTrajectory`, no simultaneous collisions, and the original BFK bound are conclusions, not inputs. |
| Exact E time shift | An actual E-certificate and a nonnegative restart time. Incoming collision values, ordered normals, particle discontinuities, and pointwise derivatives are retained, including at the new zero endpoint. |
| E raw semigroup | `2 <= d` and positive diameter. The exact well-defined domain is forward invariant; the complement is null and receives only a raw stationary fallback, not a physical certificate. The computational representative instead has the precise quantifiers `forall s, almost every Z, forall t`. |
| Countable computational-flow fibers | `2 <= d`, positive diameter, the exact governing property, a fixed nonnegative time, and a target configuration. Actual finite rational representation and branch injectivity prove countability, without a supplied branch-cover premise. This is not a claim about every fiber of the different exact-well-defined representative. |
| Nonnegative fiber operator semigroup | `2 <= d`, positive diameter, nonnegative times, and an arbitrary ENNReal-valued input. The exact-well-defined E representative's actual fibers are used; no finiteness, signed summability, measurability, or integral premise is needed for this algebraic counterpart. |

All spatial carriers are Euclidean. No torus conclusion, complete
Alexander-thesis formalization, collision-quotient smooth atlas, or full
Proposition 1.2/4.5 conclusion is implied by the local-volume theorem.
The [declaration inventory](ALEXANDER_BFK_DECLARATIONS.md) records each
source hash and links every explicit public signature.

### Verified starting checkpoint `32336f6`

At that checkpoint, all 51 task-owned Lean modules passed per-file compilation with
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

### Verified continuation after `32336f6`

This continuation adds eight modules, strengthens two existing construction
modules, and registers 51 new public declarations. The complete task-owned
inventory now contains 59 modules and 478 explicit public declarations;
each declaration occurs exactly once in each registry. Every touched
HardSphere source and the umbrella passed individual compilation with
`lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false`.
The unchanged downstream well-definedness and fixed-time-nullity modules
were also strictly recompiled. The full gate strictly compiled the tracked
axiom audit with the same options. Commands, source hashes and exit codes
are preserved in the [strict verification evidence](ALEXANDER_BFK_CONTINUATION_STRICT.json).

The unchanged `./scripts/verify.sh` passed with exit code zero in
394.510 seconds:

| Gate | Result |
|---|---|
| Full build | Passed, 10,104 build jobs |
| Generated umbrella | Passed, 1,448 modules |
| Incomplete-proof and trust scan | Passed, 1,449 Lean files |
| Import layers and acyclicity | Passed, 1,448 modules and 3,017 internal edges |
| Trust-zero public axiom audit | Passed, 9,703 declarations; only `Classical.choice`, `Quot.sound`, `propext` |
| English documentation | Passed, 21 files |
| Documentation links | Passed, 498 local links before the evidence-only additions |
| Blueprint declarations | Passed, 11,856 declarations |
| Explicit examples | No `Boltzmann/Examples.lean` exists; the unchanged script's skip applies |
| Generated/dependency cleanliness | Passed |

The [complete continuation log](ALEXANDER_BFK_CONTINUATION_VERIFY.log) has
SHA-256 `db302d054d5bf2e1b5383a063ef08d8e3fb8549bb1e199e0913efa74f3e3d2a1`.
Only evidence and handoff documentation are added after the successful gate;
English, local links, registry uniqueness and all manifest hashes are
checked again before commit. No Lean source changes after this gate.
The declaration inventory and file manifest refer to this continuation,
while the earlier full verification log remains historical evidence for
`32336f6`. Author and committer remain
`sairmath <math@sair.foundation>`.

The next autonomous step is the closed-E-gate local-finiteness bridge and
actual backward collision reconstruction, followed by finite-fiber and
measurable-branch integration. Reflected collision words must use `[0,T)`:
an incoming collision at zero has already changed positive-time endpoints,
whereas the observation-time collision has not changed its incoming value.
Original-trajectory uniqueness must compare with an arbitrary literal
original trajectory, not assume that candidate is a modified certificate.
The remaining source obligations above stay open; this verified checkpoint
does not pause or complete the continuing source-input task.
