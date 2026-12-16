module

public import Boltzmann.HardSphere.AlexanderIncomingFreeContinuation

/-!
# Admissibility of the actual incoming free continuation

Every field of Definition 3.7 is proved for the literal continuation.
The finite strict incoming carrier, with the earlier cut inserted, is an
explicit break set. This avoids assuming that an arbitrary discrete set
stays discrete after inserting a possible accumulation point.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Boltzmann.Kinetic
open scoped NNReal Topology

variable {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {U T : ℝ≥0}

private theorem position_germ {δ η : RawTrajectory d N} {t : ℝ≥0}
    (same : δ =ᶠ[𝓝 t] η) (i : Fin N) :
    trajectoryPosition δ i =ᶠ[𝓝 t] trajectoryPosition η i := by
  filter_upwards [same] with s hs
  exact congrArg (fun Z : Boltzmann.Configuration d N => (Z i).1) hs

private theorem velocity_germ {δ η : RawTrajectory d N} {t : ℝ≥0}
    (same : δ =ᶠ[𝓝 t] η) (i : Fin N) :
    trajectoryVelocity δ i =ᶠ[𝓝 t] trajectoryVelocity η i := by
  filter_upwards [same] with s hs
  exact congrArg (fun Z : Boltzmann.Configuration d N => (Z i).2) hs

/-- A finite, explicitly identified break set gives genuine affine motion
on every complementary interval, with the correct common velocity slope. -/
theorem alexanderIncomingFreeContinuation_piecewiseAffine
    (flight : FreeFlightTrajectory ε γ) (order : U < T)
    (finite : (collisionTimes ε γ ∩ Iio T).Finite) (i : Fin N) :
    PiecewiseAffineParticle (alexanderIncomingFreeContinuation γ U) i := by
  refine ⟨insert U (collisionTimes ε γ ∩ Iio T), (finite.insert U).isDiscrete, ?_⟩
  intro a b increasing disjoint
  by_cases before : b ≤ U
  · have sourceGap : ParticleCollisionFreeInterval ε γ i a b := by
      refine ⟨increasing, Set.disjoint_left.mpr ?_⟩
      intro s inside event
      exact Set.disjoint_left.mp disjoint inside
        (Or.inr ⟨particleCollisionTimes_subset_collisionTimes i event,
          inside.2.trans_le before |>.trans order⟩)
    obtain ⟨x, v, positions, velocities⟩ := flight i sourceGap
    refine ⟨x, v, ?_, ?_⟩
    · intro s inside
      change (alexanderIncomingFreeContinuation γ U s i).1 = _
      rw [alexanderIncomingFreeContinuation_eq_of_le γ (inside.2.le.trans before)]
      exact positions inside
    · intro s inside
      change (alexanderIncomingFreeContinuation γ U s i).2 = _
      rw [alexanderIncomingFreeContinuation_eq_of_le γ (inside.2.le.trans before)]
      exact velocities inside
  · have after : U ≤ a := by
      by_contra notAfter
      exact Set.disjoint_left.mp disjoint ⟨lt_of_not_ge notAfter, lt_of_not_ge before⟩
        (Or.inl rfl)
    refine ⟨(γ U i).1 - (U : ℝ) • (γ U i).2, (γ U i).2, ?_, ?_⟩
    · intro s inside
      change (alexanderIncomingFreeContinuation γ U s i).1 = _
      rw [alexanderIncomingFreeContinuation_eq_free_of_le γ (after.trans inside.1.le)]
      change (γ U i).1 + ((s : ℝ) - (U : ℝ)) • (γ U i).2 = _
      simp only [sub_smul]
      abel
    · intro s inside
      change (alexanderIncomingFreeContinuation γ U s i).2 = _
      rw [alexanderIncomingFreeContinuation_eq_free_of_le γ (after.trans inside.1.le)]
      rfl

/-- The actual continuation satisfies ALL admissibility fields. The
original terminal event may be present, but its outgoing reflection is not
performed. No admissibility of a freely extended path is postulated. -/
theorem alexanderIncomingFreeContinuation_admissible
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    (order : U < T) (finite : (collisionTimes ε γ ∩ Iio T).Finite)
    (none : ∀ s, U ≤ s → s < T → ¬ CollisionAt ε γ s) :
    AdmissibleTrajectory ε (alexanderIncomingFreeContinuation γ U) := by
  have sameHistory := alexanderIncomingFreeContinuation_prefixEquivalent admissible flight none
  have collisionLaw : ∀ {t}, t ∈ velocityDiscontinuityTimes
      (alexanderIncomingFreeContinuation γ U) →
        CollisionAt ε (alexanderIncomingFreeContinuation γ U) t := by
    rintro t ⟨i, discontinuous⟩
    have before : t < T := by
      by_contra notBefore
      exact discontinuous (alexanderIncomingFreeContinuation_velocityContinuous γ
        (order.trans_le (le_of_not_gt notBefore)) i)
    have same := sameHistory.eventuallyEq_of_lt before
    have originalDiscontinuous : VelocityDiscontinuousAt γ i t := by
      intro continuous
      exact discontinuous (continuous.congr_of_eventuallyEq (velocity_germ same i))
    obtain ⟨j, k, ω, event⟩ := admissible.collisionLaw ⟨i, originalDiscontinuous⟩
    exact ⟨j, k, ω, event.congr_of_eventuallyEq same⟩
  refine
    { piecewiseAffine := alexanderIncomingFreeContinuation_piecewiseAffine flight order finite
      positionContinuous := ?_
      velocityLeftContinuous := ?_
      discontinuityTimesDiscrete := ?_
      collisionLaw := fun {t} event => @collisionLaw t event }
  · intro i
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases before : t < T
    · exact (admissible.positionContinuous i).continuousAt.congr_of_eventuallyEq
        (position_germ (sameHistory.eventuallyEq_of_lt before) i)
    · have same := alexanderIncomingFreeContinuation_eventuallyEq_free γ
        (order.trans_le (le_of_not_gt before))
      have continuous : Continuous (trajectoryPosition
          (fun s => configurationFreeTransport ((s : ℝ) - (U : ℝ)) (γ U)) i) := by
        unfold trajectoryPosition configurationFreeTransport freeTransport Boltzmann.position
        fun_prop
      exact continuous.continuousAt.congr_of_eventuallyEq (position_germ same i)
  · intro i t
    by_cases before : t < T
    · have same := velocity_germ (sameHistory.eventuallyEq_of_lt before) i
      exact (admissible.velocityLeftContinuous i t).congr_of_eventuallyEq
        (same.filter_mono nhdsWithin_le_nhds) same.eq_of_nhds
    · exact (alexanderIncomingFreeContinuation_velocityContinuous γ
        (order.trans_le (le_of_not_gt before)) i).continuousWithinAt
  · have carrier := alexanderIncomingFreeContinuation_collisionTimes admissible flight order none
    have finiteEvents : (collisionTimes ε (alexanderIncomingFreeContinuation γ U)).Finite :=
      carrier ▸ finite
    exact (finiteEvents.subset (fun _ event => collisionLaw event)).isDiscrete

end Boltzmann.HardSphere
