module

public import Boltzmann.HardSphere.ExtendedDynamics

/-!
# Genuine time translation of extended hard-sphere certificates

The incoming value at the new time zero is retained. Left continuity is
essential to recover a collision at the new endpoint from its right-hand
velocity jump. The governing rule is the constant-true Definition 4.1 rule;
no restart invariance is claimed for arbitrary history-dependent rules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Translate a trajectory without changing its incoming endpoint value. -/
def alexanderRawTrajectoryTimeShift {d N : ℕ} (γ : RawTrajectory d N) (s : ℝ≥0) :
    RawTrajectory d N := fun t => γ (s + t)

private theorem continuous_shift_iff {Y : Type*} [TopologicalSpace Y]
    {f : ℝ≥0 → Y} (s t : ℝ≥0)
    (hl : ContinuousWithinAt f (Iic (s + t)) (s + t)) :
    ContinuousAt (fun u => f (s + u)) t ↔ ContinuousAt f (s + t) := by
  constructor
  · intro hc
    have hg : ContinuousAt (fun u : ℝ≥0 => u - s) (s + t) := by fun_prop
    have he : s + t - s = t := by simp
    have hc' : ContinuousAt (fun u => f (s + u)) (s + t - s) := by
      simpa only [he] using hc
    have hcomp : ContinuousWithinAt (fun u : ℝ≥0 => f (s + (u - s)))
        (Ici (s + t)) (s + t) := by
      exact (hc'.comp (f := fun u : ℝ≥0 => u - s) (x := s + t) hg).continuousWithinAt
    have hr : ContinuousWithinAt f (Ici (s + t)) (s + t) := by
      apply hcomp.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
      intro u hu
      have hs : s ≤ u := (show s ≤ s + t from le_self_add).trans hu
      simp only [add_tsub_cancel_of_le hs]
    exact continuousAt_iff_continuous_left_right.mpr ⟨hl, hr⟩
  · intro hc
    exact hc.comp (by fun_prop)

/-- Left continuity prevents loss of a velocity jump when its event becomes
the new time-zero endpoint. -/
theorem velocityContinuousAt_timeShift_iff {d N : ℕ} {γ : RawTrajectory d N}
    (s t : ℝ≥0) (i : Fin N)
    (hl : VelocityLeftContinuousAt γ i (s + t)) :
    VelocityContinuousAt (alexanderRawTrajectoryTimeShift γ s) i t ↔
      VelocityContinuousAt γ i (s + t) :=
  continuous_shift_iff s t hl

private theorem add_tendsto_right (s t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => s + u) (𝓝[>] t) (𝓝[>] (s + t)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun u : ℝ≥0 => s + u) t by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin
      (fun u hu => add_lt_add_right hu s)

/-- An actual collision translates with its ordered labels, oriented normal,
incoming value and outgoing right limit all unchanged. -/
theorem CollisionAtPair.timeShift {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (s t : ℝ≥0) {i j : Fin N} {ω : Boltzmann.Velocity d}
    (hl : ∀ k, VelocityLeftContinuousAt γ k (s + t))
    (collision : CollisionAtPair ε γ (s + t) i j ω) :
    CollisionAtPair ε (alexanderRawTrajectoryTimeShift γ s) t i j ω where
  precollisional := collision.precollisional
  discontinuities := {
    distinct := collision.discontinuities.distinct
    first := fun h => collision.discontinuities.first
      ((velocityContinuousAt_timeShift_iff s t i (hl i)).mp h)
    second := fun h => collision.discontinuities.second
      ((velocityContinuousAt_timeShift_iff s t j (hl j)).mp h)
    only := by
      intro k
      change (¬ VelocityContinuousAt (alexanderRawTrajectoryTimeShift γ s) k t) ↔ _
      rw [velocityContinuousAt_timeShift_iff s t k (hl k)]
      exact collision.discontinuities.only k }
  outgoing := collision.outgoing.comp (add_tendsto_right s t)

/-- Genuine free-flight pieces remain free-flight pieces after translation. -/
theorem ParticleFreeFlightOn.timeShift_addLeft {d N : ℕ} {γ : RawTrajectory d N}
    (s : ℝ≥0) {a b : ℝ≥0} {i : Fin N}
    (flight : ParticleFreeFlightOn γ i (Ioo (s + a) (s + b))) :
    ParticleFreeFlightOn (alexanderRawTrajectoryTimeShift γ s) i (Ioo a b) := by
  obtain ⟨x, v, hx, hv⟩ := flight
  refine ⟨x + (s : ℝ) • v, v, ?_, ?_⟩
  · intro u hu
    change trajectoryPosition γ i (s + u) = _
    rw [hx ⟨add_lt_add_right hu.1 s, add_lt_add_right hu.2 s⟩]
    change x + ((s + u : ℝ≥0) : ℝ) • v = x + (s : ℝ) • v + (u : ℝ) • v
    rw [NNReal.coe_add]
    module
  · intro u hu
    exact hv ⟨add_lt_add_right hu.1 s, add_lt_add_right hu.2 s⟩

/-- Definition 3.7 admissibility is preserved by a genuine nonnegative time
translation, including collisions occurring at the new time zero. -/
theorem AdmissibleTrajectory.timeShift {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (s : ℝ≥0) :
    AdmissibleTrajectory ε (alexanderRawTrajectoryTimeShift γ s) where
  piecewiseAffine := by
    intro i
    obtain ⟨breaks, discrete, flight⟩ := admissible.piecewiseAffine i
    refine ⟨(fun u : ℝ≥0 => s + u) ⁻¹' breaks,
      discrete.preimage (by fun_prop) (add_right_injective s), ?_⟩
    intro a b hab hdisjoint
    apply ParticleFreeFlightOn.timeShift_addLeft s
    apply flight (s + a) (s + b) (add_lt_add_right hab s)
    apply Set.disjoint_left.mpr
    intro u hu hbreak
    have hs : s ≤ u := (show s ≤ s + a from le_self_add).trans hu.1.le
    have huEq : s + (u - s) = u := add_tsub_cancel_of_le hs
    have huv : u - s ∈ Ioo a b := by
      constructor
      · linarith only [hu.1, huEq]
      · linarith only [hu.2, huEq]
    exact Set.disjoint_left.mp hdisjoint huv (by simpa only [Set.mem_preimage, huEq] using hbreak)
  positionContinuous := by
    intro i
    exact (admissible.positionContinuous i).comp (by fun_prop)
  velocityLeftContinuous := by
    intro i t
    exact (admissible.velocityLeftContinuous i (s + t)).comp
      (show ContinuousWithinAt (fun u : ℝ≥0 => s + u) (Iic t) t by fun_prop)
      (fun u hu => add_le_add_right hu s)
  discontinuityTimesDiscrete := by
    have he : velocityDiscontinuityTimes (alexanderRawTrajectoryTimeShift γ s) =
        (fun u : ℝ≥0 => s + u) ⁻¹' velocityDiscontinuityTimes γ := by
      ext t
      simp only [velocityDiscontinuityTimes, Set.mem_ofPred_eq, Set.mem_preimage,
        VelocityDiscontinuousAt]
      apply exists_congr
      intro i
      exact not_congr (velocityContinuousAt_timeShift_iff s t i
        (admissible.velocityLeftContinuous i (s + t)))
    rw [he]
    exact admissible.discontinuityTimesDiscrete.preimage (by fun_prop) (add_right_injective s)
  collisionLaw := by
    intro t ht
    obtain ⟨i, hi⟩ := ht
    have hsource : VelocityDiscontinuousAt γ i (s + t) := by
      intro hc
      exact hi ((velocityContinuousAt_timeShift_iff s t i
        (admissible.velocityLeftContinuous i (s + t))).mpr hc)
    obtain ⟨j, k, ω, collision⟩ := admissible.collisionLaw ⟨i, hsource⟩
    exact ⟨j, k, ω, collision.timeShift s t (fun i => admissible.velocityLeftContinuous i (s + t))⟩

/-- The pointwise equation survives translation, with the exact right-hand
within-derivative convention at the new zero endpoint. -/
theorem OriginalFreeFlightAt.timeShift_addLeft {d N : ℕ} {γ : RawTrajectory d N}
    (s t : ℝ≥0) {i : Fin N} (flight : OriginalFreeFlightAt γ i (s + t)) :
    OriginalFreeFlightAt (alexanderRawTrajectoryTimeShift γ s) i t := by
  have hderiv : HasDerivWithinAt (fun u : ℝ => (s : ℝ) + u) 1 (Ici 0) (t : ℝ) := by
    simpa using ((hasDerivAt_id (t : ℝ)).const_add (s : ℝ)).hasDerivWithinAt
  have hflight : HasDerivWithinAt (originalParticleRealTimePath γ i)
      (Boltzmann.velocity (γ (s + t) i), 0) (Ici 0) ((s : ℝ) + (t : ℝ)) := flight
  have hcomp := hflight.scomp (t : ℝ) hderiv
    (show MapsTo (fun u : ℝ => (s : ℝ) + u) (Ici 0) (Ici 0) from
      fun u hu => add_nonneg s.2 hu)
  simp only [one_smul] at hcomp
  apply hcomp.congr_of_mem _ t.2
  intro u hu
  change γ (s + u.toNNReal) i = γ (((s : ℝ) + u).toNNReal) i
  congr 2
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal u hu]
  exact (Real.coe_toNNReal _ (add_nonneg s.2 hu)).symm

/-- Restart a genuine E-certificate at any nonnegative time, including an
incoming collision state. The actual constant-true rule needs no memory of
the deleted prefix, unlike general modified or truncated dynamics. -/
def ExtendedDynamicsCertificate.timeShift {d N : ℕ} {ε : ℝ}
    {Z : Boltzmann.Configuration d N} (certificate : ExtendedDynamicsCertificate ε Z)
    (s : ℝ≥0) : ExtendedDynamicsCertificate ε (certificate.trajectory s) where
  dimension_at_least_two := certificate.dimension_at_least_two
  diameter_positive := certificate.diameter_positive
  trajectory := alexanderRawTrajectoryTimeShift certificate.trajectory s
  admissible := certificate.admissible.timeShift s
  initial := by simp only [alexanderRawTrajectoryTimeShift, add_zero]
  collision_iff_enabled := by
    intro t pair
    change ParticlePairCollisionAt ε (alexanderRawTrajectoryTimeShift certificate.trajectory s) t pair ↔
      ParticlePairPrecollisionalAt ε (alexanderRawTrajectoryTimeShift certificate.trajectory s) t pair ∧
        true = true
    constructor
    · intro collision
      exact ⟨collision.precollisional, rfl⟩
    · rintro ⟨precollisional, _⟩
      have source := (certificate.pairCollision_iff_precollisional (s + t) pair).mpr precollisional
      obtain ⟨i, j, ω, hpair, collision⟩ := source
      exact ⟨i, j, ω, hpair, collision.timeShift s t
        (fun k => certificate.admissible.velocityLeftContinuous k (s + t))⟩
  freeFlight := by
    intro i t hfree
    apply OriginalFreeFlightAt.timeShift_addLeft s t
    apply certificate.freeFlight i (s + t)
    exact hfree

/-- The restarted certificate uses the literal incoming time translate. -/
theorem ExtendedDynamicsCertificate.timeShift_trajectory {d N : ℕ} {ε : ℝ}
    {Z : Boltzmann.Configuration d N} (certificate : ExtendedDynamicsCertificate ε Z)
    (s t : ℝ≥0) :
    (certificate.timeShift s).trajectory t = certificate.trajectory (s + t) := rfl

end Boltzmann.HardSphere
