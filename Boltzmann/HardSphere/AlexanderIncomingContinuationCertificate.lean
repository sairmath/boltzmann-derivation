module

public import Boltzmann.HardSphere.AlexanderIncomingContinuationAdmissible
public import Boltzmann.HardSphere.AlexanderIncomingContinuationPointwise
public import Boltzmann.HardSphere.AlexanderIncomingClosedCut

/-!
# A constructed physical certificate for the incoming continuation

The governing property is the ORIGINAL rule strictly before the observation
and false afterwards. Every field of the existing modified certificate is
constructed from the actual path, including the pointwise derivative.
This is not a replacement hypothesis and is not a claim that the continued
path obeys the original governing property at or after the observation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Disable future collisions without altering ANY history-dependent query
strictly before the specified incoming observation. -/
def alexanderIncomingStoppedGoverningProperty {d N : ℕ} {ε : ℝ}
    (Pro : ModifiedGoverningProperty d N ε) (T : ℝ≥0) :
    ModifiedGoverningProperty d N ε :=
  fun t history pair => if t < T then Pro t history pair else false

/-- Construct every physical certificate field for the literal free
continuation. The original dimension, diameter and initial state are kept;
the finite carrier is strict at `T`, not closed at that endpoint. -/
def ModifiedDynamicsCertificate.incomingFreeContinuation
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {U T : ℝ≥0} (order : U < T)
    (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite)
    (none : ∀ s, U ≤ s → s < T → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s) :
    ModifiedDynamicsCertificate ε (alexanderIncomingStoppedGoverningProperty Pro T) Z := by
  let δ := alexanderIncomingFreeContinuation certificate.trajectory U
  let admissible := alexanderIncomingFreeContinuation_admissible certificate.admissible
    certificate.freeFlightTrajectory order finite none
  have sameHistory := alexanderIncomingFreeContinuation_prefixEquivalent certificate.admissible
    certificate.freeFlightTrajectory none
  have enabled (t : ℝ≥0) (before : t < T) (pair : DistinctParticlePair N) :
      ModifiedCollisionEnabledAt (alexanderIncomingStoppedGoverningProperty Pro T) δ admissible t pair ↔
        ModifiedCollisionEnabledAt Pro certificate.trajectory certificate.admissible t pair := by
    have smaller : TrajectoryPrefixEquivalent t δ certificate.trajectory := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro s bound
      exact trajectoryPrefixEquivalent_iff.mp sameHistory s (bound.trans before.le)
    simpa only [ModifiedCollisionEnabledAt, alexanderIncomingStoppedGoverningProperty, ite_eq_left before]
      using modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro admissible
        certificate.admissible smaller pair
  refine
    { dimension_at_least_two := certificate.dimension_at_least_two
      diameter_positive := certificate.diameter_positive
      trajectory := δ
      admissible := admissible
      initial := (alexanderIncomingFreeContinuation_eq_of_le certificate.trajectory
        (show (0 : ℝ≥0) ≤ U from zero_le)).trans certificate.initial
      collision_iff_enabled := ?_
      freeFlight := ?_ }
  · intro t pair
    by_cases before : t < T
    · rw [enabled t before pair, ← certificate.collision_iff_enabled t pair]
      unfold ParticlePairCollisionAt
      exact exists_congr fun i => exists_congr fun j => exists_congr fun ω =>
        and_congr_right fun _ => alexanderIncomingFreeContinuation_collisionAtPair_iff
          certificate.admissible certificate.freeFlightTrajectory none before i j ω
    · constructor
      · rintro ⟨i, j, ω, _pair, event⟩
        exact (alexanderIncomingFreeContinuation_noCollision certificate.trajectory
          (order.trans_le (le_of_not_gt before)) ⟨i, j, ω, event⟩).elim
      · rintro ⟨_pre, gate⟩
        simp only [alexanderIncomingStoppedGoverningProperty, ite_eq_right before, Bool.false_eq_true] at gate
  · intro i t noEnabled
    by_cases before : t < T
    · have source := certificate.freeFlight i t (by
        rintro ⟨j, distinct, gate⟩
        exact noEnabled ⟨j, distinct, (enabled t before _).mpr gate⟩)
      exact source.alexander_congr_of_eventuallyEq (sameHistory.eventuallyEq_of_lt before)
    · exact alexanderIncomingFreeContinuation_pointwise certificate.trajectory
        (order.trans_le (le_of_not_gt before)) i

/-- The constructed certificate's trajectory is the literal splice, not
an existentially postulated physical realization. -/
theorem ModifiedDynamicsCertificate.incomingFreeContinuation_trajectory
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {U T : ℝ≥0} (order : U < T)
    (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite)
    (none : ∀ s, U ≤ s → s < T → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s) :
    (certificate.incomingFreeContinuation order finite none).trajectory =
      alexanderIncomingFreeContinuation certificate.trajectory U := rfl

/-- Any positive finite incoming physical history has a constructed
admissible modified extension preserving its ENTIRE closed history and
exactly its incoming collision carrier. A collision at `T` is not retained. -/
theorem ModifiedDynamicsCertificate.exists_incomingFreeContinuation
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {T : ℝ≥0} (positive : 0 < T)
    (finite : (collisionTimes ε certificate.trajectory ∩ Iio T).Finite) :
    ∃ stopped : ModifiedDynamicsCertificate ε (alexanderIncomingStoppedGoverningProperty Pro T) Z,
      TrajectoryPrefixEquivalent T stopped.trajectory certificate.trajectory ∧
      collisionTimes ε stopped.trajectory = collisionTimes ε certificate.trajectory ∩ Iio T := by
  obtain ⟨U, _afterZero, before, free, exactLaw⟩ := alexander_exists_incomingClosedCut finite positive
  have none : ∀ s, U ≤ s → s < T → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s := by
    intro s after incoming event
    have same : s = U := le_antisymm ((exactLaw s event).mp incoming) after
    exact free (same ▸ event)
  refine ⟨certificate.incomingFreeContinuation before finite none, ?_, ?_⟩
  · exact alexanderIncomingFreeContinuation_prefixEquivalent certificate.admissible
      certificate.freeFlightTrajectory none
  · exact alexanderIncomingFreeContinuation_collisionTimes certificate.admissible
      certificate.freeFlightTrajectory before none

end Boltzmann.HardSphere
