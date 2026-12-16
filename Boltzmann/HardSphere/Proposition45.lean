module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.RegularTrajectory
public import Boltzmann.HardSphere.TruncatedDynamics

/-!
# Proposition 4.5: dynamics, transport, and collision bounds

This file records the parts of paper Proposition 4.5 not already isolated in
`TruncatedDynamics.lean`: almost-everywhere well-definedness, agreement of
E-dynamics with O-dynamics on `D_N`, the E-flow and E-transport semigroup
laws, preservation of the `L1` integral by E- and T-transport, and the common
collision-bound sentence in part (5).

No regularity theorem is postulated.  The Alexander-type exceptional-set
input and the BFK/subcollection-billiard collision input are explicit
structures parameterized by supplied total E- and T-realizations.  The
remaining dynamical laws are likewise source-exact propositions; the final
constructor merely packages proofs of those propositions.

There are four source boundaries which must remain visible.

* Appendix A states fixed-time collision nullity after the time has been
  fixed.  It is therefore encoded as `forall t, volume (...) = 0`, separately
  from the single null set used for almost-everywhere well-definedness and
  finite-time nonaccumulation.  It is not strengthened to a common null set
  containing collisions at every time.
* Proposition 4.5(2) uses the non-strict hard-sphere domain `D_N`, defined by
  pairwise distance `>= epsilon`.  Its Appendix A proof instead invokes
  strict initial separation.  The non-strict printed claim is retained as an
  explicit field and is not derived from that strict argument.
* Equation (4.4) prints the integral of `S(t)f`, not an `L1` norm.  The exact
  real-valued formulation below requires input integrability, produces a
  summable fiber realization of equation (3.4), proves integrability of the
  result, and equates the two Bochner integrals.  No absolute-value identity
  is silently added.
* `TruncatedDynamics.lean` exposes both the literal atom-count reading of
  equation (4.2) and the downstream particle-line reading.  The technical
  specifications below retain an explicit `reading` parameter.  The
  `Proposition45Printed...` aliases at the end specialize it to the literal
  Definition-4.3 gate; no equality of the two readings is assumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ## Appendix A's exceptional initial configurations -/

/-- Two genuinely different unordered particle pairs collide at the same
time.  This is the literal simultaneous-collision pathology listed in
Appendix A; merely reversing the order of the same pair does not count as a
second collision. -/
def HasTwoDistinctCollisionsAtSameTime {d N : ℕ} (epsilon : ℝ)
    (trajectory : RawTrajectory d N) : Prop :=
  ∃ (t : ℝ≥0) (i j k l : Fin N)
    (omega omega' : Boltzmann.Velocity d),
    CollisionAtPair epsilon trajectory t i j omega ∧
      CollisionAtPair epsilon trajectory t k l omega' ∧
      ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))

/-- Definition 3.7's exact-discontinuity collision encoding already rules
out two distinct simultaneous pairs whenever collision witnesses exist. -/
theorem not_hasTwoDistinctCollisionsAtSameTime_of_trajectory
    {d N : ℕ} {epsilon : ℝ} (trajectory : RawTrajectory d N) :
    ¬ HasTwoDistinctCollisionsAtSameTime epsilon trajectory := by
  rintro ⟨t, i, j, k, l, omega, omega', first, second, distinct⟩
  exact distinct (first.eq_or_swap second)

/-- A modified trajectory has infinitely many collisions in some bounded
nonnegative-time interval.  On the paper's time domain, every bounded
interval is contained in `[0,T]` for some `T`, so this is exactly the
finite-time-accumulation pathology from Appendix A. -/
def HasInfinitelyManyCollisionsInFiniteTime {d N : ℕ} (epsilon : ℝ)
    (trajectory : RawTrajectory d N) : Prop :=
  ∃ T : ℝ≥0, ¬ (collisionTimesUpTo epsilon trajectory T).Finite

/-- Initial configurations whose selected modified trajectory has two
distinct simultaneous collision pairs. -/
def modifiedSimultaneousCollisionInitialSet
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | HasTwoDistinctCollisionsAtSameTime epsilon
    (realization.certificate z0).trajectory}

/-- Initial configurations whose selected modified trajectory has infinitely
many collisions on at least one bounded interval. -/
def modifiedFiniteTimeCollisionAccumulationInitialSet
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | HasInfinitelyManyCollisionsInFiniteTime epsilon
    (realization.certificate z0).trajectory}

/-- Initial configurations whose selected modified trajectory collides at
one prescribed time.  The time is an argument outside the set, matching the
quantifier order in Appendix A. -/
def modifiedCollisionAtFixedTimeInitialSet
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | CollisionAt epsilon (realization.certificate z0).trajectory t}

/-- The simultaneous-collision initial set is empty for the exact
Definition-3.7 collision representation. -/
theorem modifiedSimultaneousCollisionInitialSet_eq_empty
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) :
    modifiedSimultaneousCollisionInitialSet realization = ∅ := by
  ext z0
  simp only [modifiedSimultaneousCollisionInitialSet, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  exact not_hasTwoDistinctCollisionsAtSameTime_of_trajectory _

/-- Consequently the first Appendix-A pathology is null without an external
measure-theoretic input; the substantive inputs are uniqueness, exclusion of
finite-time accumulation, and fixed-time collision nullity. -/
theorem volume_modifiedSimultaneousCollisionInitialSet
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) :
    volume (modifiedSimultaneousCollisionInitialSet realization) = 0 := by
  rw [modifiedSimultaneousCollisionInitialSet_eq_empty]
  exact measure_empty

/-! ## Proposition 4.5(1) and the Alexander-type input -/

/-- Proposition 4.5(1), with its two concrete modified dynamics and literal
ambient Lebesgue almost-everywhere quantifiers.  `WellDefinedAt` contains an
admissible Definition-3.15 certificate and uniqueness of its trajectory. -/
def Proposition45Part1Claim
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma) : Prop :=
  ExtendedDynamicsWellDefinedAE d N epsilon ∧
    Definition43TruncatedDynamicsWellDefinedAE reading context

/-- The precise external Alexander-type input used for E- and T-dynamics in
Appendix A.  A single null set controls well-definedness and bounded-interval
collision finiteness for both selected realizations.  Fixed-time collision
nullity has the source's separate `forall t` quantifier.

This is data to be supplied, not a theorem for arbitrary governing
properties. -/
structure Proposition45AlexanderRegularityInput
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization reading context) where
  exceptional : Set (Boltzmann.Configuration d N)
  exceptional_null : volume exceptional = 0
  extended_wellDefined_off_exceptional :
    ∀ z0, z0 ∉ exceptional → ExtendedDynamicsWellDefinedAt epsilon z0
  truncated_wellDefined_off_exceptional :
    ∀ z0, z0 ∉ exceptional →
      Definition43TruncatedDynamicsWellDefinedAt reading context z0
  extended_finiteCollisions_off_exceptional :
    ∀ z0, z0 ∉ exceptional → ∀ T : ℝ≥0,
      (collisionTimesUpTo epsilon
        (extended.certificate z0).trajectory T).Finite
  truncated_finiteCollisions_off_exceptional :
    ∀ z0, z0 ∉ exceptional → ∀ T : ℝ≥0,
      (collisionTimesUpTo epsilon
        (truncated.certificate z0).trajectory T).Finite
  extended_fixedTimeCollision_null : ∀ t : ℝ≥0,
    volume (modifiedCollisionAtFixedTimeInitialSet extended t) = 0
  truncated_fixedTimeCollision_null : ∀ t : ℝ≥0,
    volume (modifiedCollisionAtFixedTimeInitialSet truncated t) = 0

/-- The common exceptional set contains every selected E-trajectory with a
finite-time collision accumulation. -/
theorem Proposition45AlexanderRegularityInput.extended_accumulation_subset
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    (input : Proposition45AlexanderRegularityInput
      reading context extended truncated) :
    modifiedFiniteTimeCollisionAccumulationInitialSet extended ⊆
      input.exceptional := by
  intro z0 hz0
  by_contra hnot
  obtain ⟨T, hinfinite⟩ := hz0
  exact hinfinite (input.extended_finiteCollisions_off_exceptional z0 hnot T)

/-- The same common exceptional set contains every selected T-trajectory
with a finite-time collision accumulation. -/
theorem Proposition45AlexanderRegularityInput.truncated_accumulation_subset
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    (input : Proposition45AlexanderRegularityInput
      reading context extended truncated) :
    modifiedFiniteTimeCollisionAccumulationInitialSet truncated ⊆
      input.exceptional := by
  intro z0 hz0
  by_contra hnot
  obtain ⟨T, hinfinite⟩ := hz0
  exact hinfinite (input.truncated_finiteCollisions_off_exceptional z0 hnot T)

/-- The explicit Alexander input implies exactly Proposition 4.5(1). -/
theorem Proposition45AlexanderRegularityInput.part1
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    (input : Proposition45AlexanderRegularityInput
      reading context extended truncated) :
    Proposition45Part1Claim reading context := by
  constructor
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
      with z0 hz0
    exact input.extended_wellDefined_off_exceptional z0 hz0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
      with z0 hz0
    exact input.truncated_wellDefined_off_exceptional z0 hz0

/-! ## Proposition 4.5(2): E/O agreement on `D_N` -/

/-- A real-valued ambient function is supported in the paper's non-overlap
domain `D_N`: it vanishes at every configuration outside that domain. -/
def SupportedInNonoverlap {d N : ℕ} (epsilon : ℝ)
    (f : Boltzmann.Configuration d N → ℝ) : Prop :=
  ∀ z, ¬ Boltzmann.Nonoverlap epsilon z → f z = 0

/-- The regular-domain O-transport operator, extended by zero to ambient
configuration space.  Its exceptional-set values are only a representative;
all comparison claims below are ambient almost-everywhere equalities. -/
noncomputable def proposition45OriginalAmbientFlowOperator
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ) :
    Boltzmann.Configuration d N → ℝ :=
  Function.extend Subtype.val
    (original.flowOperator t (fun input => f input)) (fun _ => 0)

@[simp]
theorem proposition45OriginalAmbientFlowOperator_apply_regular
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ)
    (z : OriginalRegularConfiguration
      d N epsilon original.exceptional) :
    proposition45OriginalAmbientFlowOperator original t f z =
      original.flowOperator t (fun input => f input) z := by
  exact Function.extend_val_apply z.property

/-- The trajectory and flow-map part of Proposition 4.5(2), on the literal
non-strict domain `D_N` after removal of the original-flow exceptional set. -/
def Proposition45ExtendedOriginalTrajectoryAgreement
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop :=
  ∀ (z0 : OriginalRegularConfiguration
      d N epsilon original.exceptional) (t : ℝ≥0),
    extendedTrajectory (extended.certificate z0) t =
      original.trajectory z0 t

/-- The flow-map spelling of the same E/O comparison. -/
def Proposition45ExtendedOriginalFlowMapAgreement
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop :=
  ∀ (z0 : OriginalRegularConfiguration
      d N epsilon original.exceptional) (t : ℝ≥0),
    extendedFlowMap extended t z0 = original.flow t z0

/-- The trajectory and flow-map statements in Proposition 4.5(2) are
definitionally equivalent for the supplied realizations. -/
theorem proposition45ExtendedOriginalTrajectoryAgreement_iff_flowMap
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon) :
    Proposition45ExtendedOriginalTrajectoryAgreement original extended ↔
      Proposition45ExtendedOriginalFlowMapAgreement original extended := by
  rfl

/-- The transport-operator statement in Proposition 4.5(2).  For every
real input supported in `D_N`, the exact fiber series is summable and
E-transport agrees almost everywhere with the zero-extended O-transport
representative. -/
def Proposition45ExtendedOriginalTransportAgreement
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop :=
  ∀ (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ),
    SupportedInNonoverlap epsilon f →
      ∃ summable : ModifiedFlowFiberSummable extended t f,
      modifiedFlowOperator extended t f summable =ᵐ[volume]
        proposition45OriginalAmbientFlowOperator original t f

/-- Exact source-facing package for Proposition 4.5(2). -/
structure Proposition45Part2Spec
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop where
  trajectory_agreement :
    Proposition45ExtendedOriginalTrajectoryAgreement original extended
  transport_agreement :
    Proposition45ExtendedOriginalTransportAgreement original extended

/-- Projection of the printed flow-map equality from the part-(2) package. -/
theorem Proposition45Part2Spec.flowMap_agreement
    {d N : ℕ} {epsilon originalBound : ℝ}
    {original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound}
    {extended : ExtendedDynamicsRealization d N epsilon}
    (spec : Proposition45Part2Spec original extended) :
    Proposition45ExtendedOriginalFlowMapAgreement original extended :=
  (proposition45ExtendedOriginalTrajectoryAgreement_iff_flowMap
    original extended).1 spec.trajectory_agreement

/-! ## Proposition 4.5(3): E-flow and E-transport semigroups -/

/-- Equation (4.3)'s E-flow law, with the same composition order printed in
the paper: `H(t+s) = H(t) H(s)`. -/
def Proposition45ExtendedFlowSemigroupClaim
    {d N : ℕ} {epsilon : ℝ}
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop :=
  ∀ (t s : ℝ≥0) (z0 : Boltzmann.Configuration d N),
    extendedFlowMap extended (t + s) z0 =
      extendedFlowMap extended t (extendedFlowMap extended s z0)

/-- Equation (4.3)'s E-transport semigroup law for the exact real fiber sums
of equation (3.4).  The first field prevents the statement from becoming
vacuous: every displayed fiber series is summable. -/
structure Proposition45ExtendedTransportSemigroupSpec
    {d N : ℕ} {epsilon : ℝ}
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop where
  fiberSummable : ∀ (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ),
    ModifiedFlowFiberSummable extended t f
  semigroup : ∀ (t s : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ),
    modifiedFlowOperator extended (t + s) f (fiberSummable (t + s) f) =
      modifiedFlowOperator extended t
        (modifiedFlowOperator extended s f (fiberSummable s f))
        (fiberSummable t
          (modifiedFlowOperator extended s f (fiberSummable s f)))

/-- Exact source-facing package for both equalities in (4.3). -/
structure Proposition45Part3Spec
    {d N : ℕ} {epsilon : ℝ}
    (extended : ExtendedDynamicsRealization d N epsilon) : Prop where
  flow_semigroup : Proposition45ExtendedFlowSemigroupClaim extended
  transport_semigroup : Proposition45ExtendedTransportSemigroupSpec extended

/-! ## Proposition 4.5(4): equation (4.4) -/

/-- A witness that one exact equation-(3.4) signed fiber sum is integrable
and has the same integral as its integrable input. -/
structure ModifiedFlowL1IntegralWitness
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ) : Prop where
  fiberSummable : ModifiedFlowFiberSummable realization t f
  transportedIntegrable : Integrable
    (modifiedFlowOperator realization t f fiberSummable)
  integral_eq :
    (∫ z, modifiedFlowOperator realization t f fiberSummable z ∂volume) =
      ∫ z, f z ∂volume

/-- The exact real-valued `L1` integral-preservation claim in (4.4). -/
def ModifiedFlowPreservesL1Integral
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) : Prop :=
  ∀ (t : ℝ≥0) (f : Boltzmann.Configuration d N → ℝ),
    Integrable f → ModifiedFlowL1IntegralWitness realization t f

/-- Exact source-facing package for both E- and T-identities in (4.4). -/
structure Proposition45Part4Spec
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization reading context) :
    Prop where
  extended_preserves_integral : ModifiedFlowPreservesL1Integral extended
  truncated_preserves_integral : ModifiedFlowPreservesL1Integral truncated

/-! ## Proposition 4.5(5): the common collision-bound sentence -/

/-- Increase the numerical constant in an original-dynamics global collision
bound without changing any trajectory content. -/
theorem OriginalGlobalCollisionBound.mono
    {d N : ℕ} {epsilon firstBound secondBound : ℝ}
    {trajectory : RawTrajectory d N}
    (bound : OriginalGlobalCollisionBound epsilon trajectory firstBound)
    (hle : firstBound ≤ secondBound) :
    OriginalGlobalCollisionBound epsilon trajectory secondBound where
  collisionTimesFinite := bound.collisionTimesFinite
  collisionCount_le := bound.collisionCount_le.trans hle

/-- Increase the numerical constant in a modified-dynamics global collision
bound without changing admissibility or finiteness. -/
theorem GlobalCollisionBound.mono
    {d N : ℕ} {epsilon firstBound secondBound : ℝ}
    {trajectory : RawTrajectory d N}
    (bound : GlobalCollisionBound epsilon trajectory firstBound)
    (hle : firstBound ≤ secondBound) :
    GlobalCollisionBound epsilon trajectory secondBound where
  admissible := bound.admissible
  collisionTimesFinite := bound.collisionTimesFinite
  collisionCount_le := bound.collisionCount_le.trans hle

/-- The last sentence of Proposition 4.5(5): one numerical function of only
`(d,N)` uniformly bounds collision counts for regular O-trajectories and
almost every E- and T-trajectory.  The E/T almost-everywhere qualifiers make
the paper's standing convention about discarded null sets explicit. -/
structure Proposition45CollisionBoundSpec
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization reading context)
    (bound : ℕ → ℕ → ℝ) : Prop where
  bound_nonnegative : 0 ≤ bound d N
  original_collisionBound :
    ∀ z0 : OriginalRegularConfiguration
      d N epsilon original.exceptional,
      OriginalGlobalCollisionBound epsilon (original.trajectory z0) (bound d N)
  extended_collisionBound :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      GlobalCollisionBound epsilon
        (extended.certificate z0).trajectory (bound d N)
  truncated_collisionBound :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      GlobalCollisionBound epsilon
        (truncated.certificate z0).trajectory (bound d N)

/-- Explicit BFK and subcollection-billiard premises used by Appendix A.

The first field is the exact ordinary numerical bound
`(32 N^(3/2))^(N^2)`.  The second is the exact E-bound
`choose(N,2) * (32 N^(3/2))^(N^2)`.  The T-bound and the common dominating
function remain explicit because their derivation from the already isolated
cluster invariant has not been formalized. -/
structure Proposition45BFKTypeCollisionInput
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization reading context)
    (commonBound : ℕ → ℕ → ℝ) : Prop where
  commonBound_nonnegative : 0 ≤ commonBound d N
  ordinary_bFK :
    ∀ z0 : OriginalRegularConfiguration
      d N epsilon original.exceptional,
      OriginalGlobalCollisionBound epsilon (original.trajectory z0)
        (bFKCollisionBound N)
  extended_subcollection_bFK :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      SatisfiesExtendedCollisionBound epsilon
        (extended.certificate z0).trajectory
  truncated_uniform :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      GlobalCollisionBound epsilon
        (truncated.certificate z0).trajectory (commonBound d N)
  ordinary_le_common : bFKCollisionBound N ≤ commonBound d N
  extended_le_common : extendedCollisionBound N ≤ commonBound d N

/-- The explicit BFK-type premises produce the common collision-bound
sentence of Proposition 4.5(5). -/
theorem Proposition45BFKTypeCollisionInput.collisionBoundSpec
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    {commonBound : ℕ → ℕ → ℝ}
    (input : Proposition45BFKTypeCollisionInput
      original extended truncated commonBound) :
    Proposition45CollisionBoundSpec original extended truncated
      commonBound := by
  refine
    { bound_nonnegative := input.commonBound_nonnegative
      original_collisionBound := ?_
      extended_collisionBound := ?_
      truncated_collisionBound := input.truncated_uniform }
  · intro z0
    exact (input.ordinary_bFK z0).mono input.ordinary_le_common
  · filter_upwards [input.extended_subcollection_bFK] with z0 hz0
    exact GlobalCollisionBound.mono hz0 input.extended_le_common

/-! ## The complete Proposition-4.5 specification -/

/-- The portions of Proposition 4.5 formalized in this file.  The first
cluster-bound sentence of part (5) remains the separately named exact claim
`Proposition45Part5TruncatedClusterBoundsClaim` in
`TruncatedDynamics.lean`. -/
structure Proposition45RemainingSpec
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization reading context)
    (collisionBound : ℕ → ℕ → ℝ) : Prop where
  part1 : Proposition45Part1Claim reading context
  part2 : Proposition45Part2Spec original extended
  part3 : Proposition45Part3Spec extended
  part4 : Proposition45Part4Spec extended truncated
  collision_bound : Proposition45CollisionBoundSpec
    original extended truncated collisionBound

/-- Package independently supplied proofs of parts (2)-(4) with the explicit
Alexander and BFK-type inputs.  This theorem performs no hidden existence,
regularity, transport, or billiard argument. -/
theorem proposition45RemainingSpec_of_inputs
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization reading context}
    {collisionBound : ℕ → ℕ → ℝ}
    (alexander : Proposition45AlexanderRegularityInput
      reading context extended truncated)
    (bfk : Proposition45BFKTypeCollisionInput
      original extended truncated collisionBound)
    (part2 : Proposition45Part2Spec original extended)
    (part3 : Proposition45Part3Spec extended)
    (part4 : Proposition45Part4Spec extended truncated) :
    Proposition45RemainingSpec reading context original extended truncated
      collisionBound where
  part1 := alexander.part1
  part2 := part2
  part3 := part3
  part4 := part4
  collision_bound := bfk.collisionBoundSpec

/-! ## Literal Definition-4.3 specializations -/

/-- The supplied T-realization using equation (4.2)'s literal printed
atom-count reading. -/
abbrev Proposition45PrintedTruncatedDynamicsRealization
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma) :=
  Definition43TruncatedDynamicsRealization .printedAtomCount context

/-- Proposition 4.5(1) specialized to the literal printed Definition-4.3
governing gate. -/
abbrev Proposition45PrintedPart1Claim
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma) : Prop :=
  Proposition45Part1Claim .printedAtomCount context

/-- The Alexander input specialized to the literal printed T-dynamics. -/
abbrev Proposition45PrintedAlexanderRegularityInput
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Proposition45PrintedTruncatedDynamicsRealization context) :=
  Proposition45AlexanderRegularityInput
    .printedAtomCount context extended truncated

/-- Equation (4.4) specialized to E-dynamics and the literal printed
T-dynamics. -/
abbrev Proposition45PrintedPart4Spec
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Proposition45PrintedTruncatedDynamicsRealization context) :
    Prop :=
  Proposition45Part4Spec extended truncated

/-- The common collision-bound sentence specialized to the literal printed
T-dynamics. -/
abbrev Proposition45PrintedCollisionBoundSpec
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Proposition45PrintedTruncatedDynamicsRealization context)
    (bound : ℕ → ℕ → ℝ) : Prop :=
  Proposition45CollisionBoundSpec original extended truncated bound

/-- The explicit BFK-type input specialized to the literal printed
T-dynamics. -/
abbrev Proposition45PrintedBFKTypeCollisionInput
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma}
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Proposition45PrintedTruncatedDynamicsRealization context)
    (bound : ℕ → ℕ → ℝ) : Prop :=
  Proposition45BFKTypeCollisionInput original extended truncated bound

/-- All remaining clauses of Proposition 4.5, specialized to the literal
printed Definition-4.3 T-dynamics. -/
abbrev Proposition45PrintedRemainingSpec
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Proposition45PrintedTruncatedDynamicsRealization context)
    (collisionBound : ℕ → ℕ → ℝ) : Prop :=
  Proposition45RemainingSpec .printedAtomCount context original extended
    truncated collisionBound

/-! ## One source-facing package, including both sentences of part (5) -/

/-- A single source-facing specification of Proposition 4.5.

The T-realization uses the particle-line reading required by the explicit
subscript in part (5) and by Definition 4.6.  To avoid silently repairing the
atom-count notation printed in equation (4.2), the complete package also
requires the exact gate-equivalence obligation
`Definition43AtomParticleSizeNotationBridge`.  The semantically certified
context exposes the independent obligation that the selected history view is
the paper's unique local C-molecule reduction.

This structure is a proposition about supplied realizations and inputs.  It
does not assert that any realization, bridge, or external regularity witness
exists. -/
structure Proposition45SourceStatement
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : SemanticallyCertifiedDefinition43TruncationContext
      d N epsilon tau Lambda Gamma)
    (original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound)
    (extended : ExtendedDynamicsRealization d N epsilon)
    (truncated : Definition43TruncatedDynamicsRealization .particleLineCount
      context.toDefinition43TruncationContext)
    (collisionBound : ℕ → ℕ → ℝ) : Prop where
  definition43_size_notation_bridge :
    Definition43AtomParticleSizeNotationBridge
      context.toDefinition43TruncationContext
  part1 : Proposition45Part1Claim .particleLineCount
    context.toDefinition43TruncationContext
  part2 : Proposition45Part2Spec original extended
  part3 : Proposition45Part3Spec extended
  part4 : Proposition45Part4Spec extended truncated
  part5_cluster_bounds :
    Proposition45Part5TruncatedClusterBoundsClaim context
  part5_collision_bound : Proposition45CollisionBoundSpec
    original extended truncated collisionBound

/-- Package the explicit semantic bridge, the already isolated first
sentence of part (5), the Alexander/BFK-type inputs, and independent proofs of
parts (2)-(4) into `Proposition45SourceStatement`.  The proof is only field
assembly. -/
theorem proposition45SourceStatement_of_inputs
    {d N : ℕ} {epsilon originalBound : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {context : SemanticallyCertifiedDefinition43TruncationContext
      d N epsilon tau Lambda Gamma}
    {original : OriginalHardSphereFlowCertificate
      d N epsilon originalBound}
    {extended : ExtendedDynamicsRealization d N epsilon}
    {truncated : Definition43TruncatedDynamicsRealization .particleLineCount
      context.toDefinition43TruncationContext}
    {collisionBound : ℕ → ℕ → ℝ}
    (sizeBridge : Definition43AtomParticleSizeNotationBridge
      context.toDefinition43TruncationContext)
    (alexander : Proposition45AlexanderRegularityInput .particleLineCount
      context.toDefinition43TruncationContext extended truncated)
    (bfk : Proposition45BFKTypeCollisionInput
      original extended truncated collisionBound)
    (part2 : Proposition45Part2Spec original extended)
    (part3 : Proposition45Part3Spec extended)
    (part4 : Proposition45Part4Spec extended truncated)
    (clusterBounds : Proposition45Part5TruncatedClusterBoundsClaim context) :
    Proposition45SourceStatement context original extended truncated
      collisionBound where
  definition43_size_notation_bridge := sizeBridge
  part1 := alexander.part1
  part2 := part2
  part3 := part3
  part4 := part4
  part5_cluster_bounds := clusterBounds
  part5_collision_bound := bfk.collisionBoundSpec

end

end Boltzmann.HardSphere
