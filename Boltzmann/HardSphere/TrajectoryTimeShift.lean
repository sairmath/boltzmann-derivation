module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.ExtendedDynamics

/-!
# Time shifts of trajectories

Locked source: arXiv:2408.07818v3, Definition 3.7, printed page 28;
Definition 3.15, printed page 30; Definition 4.1, printed page 34;
Proposition 4.5(3), printed page 35.

The E-flow satisfies the semigroup law of (4.3) because its governing
property is constant in time: the time shift `t ↦ γ(t + s)` of an
E-certificate from `z_0` is an E-certificate from `γ(s)`.  This file proves
that, predicate by predicate.  The one point of care is the initial time of
the shifted trajectory: continuity of the shift at `0` is right-continuity
of the original at `s`, which becomes two-sided continuity through the
left-continuous velocity convention of Definition 3.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Topology
open scoped NNReal

noncomputable section

/-! ## The topological core on `ℝ≥0` -/

section Core

variable {X : Type*} [TopologicalSpace X]

theorem shift_continuousAt_of (γ : ℝ≥0 → X) (s t : ℝ≥0) (h : ContinuousAt γ (t + s)) :
    ContinuousAt (fun u => γ (u + s)) t := by
  have hφ : ContinuousAt (fun u : ℝ≥0 => u + s) t := (continuous_add_const s).continuousAt
  exact ContinuousAt.comp (g := γ) (f := fun u => u + s) h hφ

omit [TopologicalSpace X] in
theorem eventually_add_tsub (s t : ℝ≥0) (ht : t ≠ 0) :
    ∀ᶠ w in 𝓝 (t + s), w - s + s = w := by
  have hlt : s < t + s := lt_add_of_pos_left s (pos_iff_ne_zero.mpr ht)
  filter_upwards [Ioi_mem_nhds hlt] with w hw
  exact tsub_add_cancel_of_le (le_of_lt hw)

theorem continuousAt_of_shift (γ : ℝ≥0 → X) (s t : ℝ≥0) (ht : t ≠ 0)
    (h : ContinuousAt (fun u => γ (u + s)) t) : ContinuousAt γ (t + s) := by
  have hsub : ContinuousAt (fun w : ℝ≥0 => w - s) (t + s) :=
    (continuous_id.sub continuous_const).continuousAt
  have h' : ContinuousAt (fun u => γ (u + s)) ((t + s) - s) := by
    rw [add_tsub_cancel_right]; exact h
  have hcomp : ContinuousAt (fun w => γ (w - s + s)) (t + s) :=
    ContinuousAt.comp (g := fun u => γ (u + s)) (f := fun w => w - s) h' hsub
  refine hcomp.congr ?_
  filter_upwards [eventually_add_tsub s t ht] with w hw
  rw [hw]

theorem continuousWithinAt_Ici_of_shift (γ : ℝ≥0 → X) (s : ℝ≥0)
    (h : ContinuousAt (fun u => γ (u + s)) 0) : ContinuousWithinAt γ (Set.Ici s) s := by
  have hsub : ContinuousAt (fun w : ℝ≥0 => w - s) s :=
    (continuous_id.sub continuous_const).continuousAt
  have h' : ContinuousAt (fun u => γ (u + s)) (s - s) := by
    rw [tsub_self]; exact h
  have hcomp : ContinuousWithinAt (fun w => γ (w - s + s)) (Set.Ici s) s :=
    (ContinuousAt.comp (g := fun u => γ (u + s)) (f := fun w => w - s) h' hsub).continuousWithinAt
  refine hcomp.congr ?_ ?_
  · intro w hw
    rw [tsub_add_cancel_of_le (Set.mem_Ici.mp hw)]
  · rw [tsub_add_cancel_of_le le_rfl]

/-- Continuity of the shift at `t` is continuity of the original at `t + s`,
given left continuity of the original there. -/
theorem continuousAt_shift_iff (γ : ℝ≥0 → X) (s t : ℝ≥0)
    (hleft : ContinuousWithinAt γ (Set.Iic (t + s)) (t + s)) :
    ContinuousAt (fun u => γ (u + s)) t ↔ ContinuousAt γ (t + s) := by
  refine ⟨fun h => ?_, shift_continuousAt_of γ s t⟩
  by_cases ht : t = 0
  · subst ht
    rw [zero_add] at hleft ⊢
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨hleft, continuousWithinAt_Ici_of_shift γ s h⟩
  · exact continuousAt_of_shift γ s t ht h

/-- Left continuity shifts. -/
theorem continuousWithinAt_Iic_shift (γ : ℝ≥0 → X) (s t : ℝ≥0)
    (h : ContinuousWithinAt γ (Set.Iic (t + s)) (t + s)) :
    ContinuousWithinAt (fun u => γ (u + s)) (Set.Iic t) t := by
  have hφ : ContinuousWithinAt (fun u : ℝ≥0 => u + s) (Set.Iic t) t :=
    (continuous_add_const s).continuousWithinAt
  exact ContinuousWithinAt.comp (g := γ) (f := fun u => u + s) h hφ
    fun u hu => show u + s ≤ t + s from (add_le_add_iff_right s).mpr (Set.mem_Iic.mp hu)

omit [TopologicalSpace X] in
theorem tendsto_shift_right (γ : ℝ≥0 → X) (s t : ℝ≥0) (l : Filter X)
    (h : Tendsto γ (𝓝[>] (t + s)) l) : Tendsto (fun u => γ (u + s)) (𝓝[>] t) l := by
  have hφ : Tendsto (fun u : ℝ≥0 => u + s) (𝓝[>] t) (𝓝[>] (t + s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_add_const s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    show t + s < u + s
    exact (add_lt_add_iff_right s).mpr (Set.mem_Ioi.mp hu)
  exact h.comp hφ

omit [TopologicalSpace X] in
theorem tendsto_right_of_shift (γ : ℝ≥0 → X) (s t : ℝ≥0) (l : Filter X)
    (h : Tendsto (fun u => γ (u + s)) (𝓝[>] t) l) : Tendsto γ (𝓝[>] (t + s)) l := by
  have hsub : Tendsto (fun w : ℝ≥0 => w - s) (𝓝[>] (t + s)) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun w : ℝ≥0 => w - s) (t + s) :=
        (continuous_id.sub continuous_const).continuousAt
      have := hc.tendsto
      rw [add_tsub_cancel_right] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show t < w - s
      exact lt_tsub_of_add_lt_right (Set.mem_Ioi.mp hw)
  have := h.comp hsub
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show γ (w - s + s) = γ w
  have hs : s ≤ w := le_of_lt (lt_of_le_of_lt (le_add_self : s ≤ t + s) hw)
  rw [tsub_add_cancel_of_le hs]

omit [TopologicalSpace X] in
theorem tendsto_shift_right_iff (γ : ℝ≥0 → X) (s t : ℝ≥0) (l : Filter X) :
    Tendsto (fun u => γ (u + s)) (𝓝[>] t) l ↔ Tendsto γ (𝓝[>] (t + s)) l :=
  ⟨tendsto_right_of_shift γ s t l, tendsto_shift_right γ s t l⟩

end Core

/-- The preimage of a discrete set of times under a time shift is discrete. -/
theorem isDiscrete_preimage_add_const {S : Set ℝ≥0} (h : IsDiscrete S) (s : ℝ≥0) :
    IsDiscrete ((fun u : ℝ≥0 => u + s) ⁻¹' S) := by
  have hiso : Isometry (fun u : ℝ≥0 => u + s) :=
    Isometry.of_dist_eq fun a b => by simp [NNReal.dist_eq]
  haveI : DiscreteTopology S := h.to_subtype
  exact ⟨(hiso.isEmbedding.restrictPreimage S).discreteTopology⟩

/-! ## Time shifts of trajectories -/

variable {d N : ℕ}

/-- The trajectory started at time `s`. -/
def shiftTrajectory (γ : RawTrajectory d N) (s : ℝ≥0) : RawTrajectory d N :=
  fun t => γ (t + s)

@[simp]
theorem shiftTrajectory_apply (γ : RawTrajectory d N) (s t : ℝ≥0) :
    shiftTrajectory γ s t = γ (t + s) :=
  rfl

theorem trajectoryVelocity_shift (γ : RawTrajectory d N) (s : ℝ≥0) (i : Fin N) :
    trajectoryVelocity (shiftTrajectory γ s) i = fun u => trajectoryVelocity γ i (u + s) :=
  rfl

theorem trajectoryPosition_shift (γ : RawTrajectory d N) (s : ℝ≥0) (i : Fin N) :
    trajectoryPosition (shiftTrajectory γ s) i = fun u => trajectoryPosition γ i (u + s) :=
  rfl

theorem velocityLeftContinuousAt_shift {γ : RawTrajectory d N} {s : ℝ≥0} {i : Fin N} {t : ℝ≥0}
    (h : VelocityLeftContinuousAt γ i (t + s)) :
    VelocityLeftContinuousAt (shiftTrajectory γ s) i t :=
  continuousWithinAt_Iic_shift (trajectoryVelocity γ i) s t h

theorem velocityContinuousAt_shift_iff {γ : RawTrajectory d N} {s : ℝ≥0} {i : Fin N} {t : ℝ≥0}
    (hleft : VelocityLeftContinuousAt γ i (t + s)) :
    VelocityContinuousAt (shiftTrajectory γ s) i t ↔ VelocityContinuousAt γ i (t + s) :=
  continuousAt_shift_iff (trajectoryVelocity γ i) s t hleft

theorem velocityDiscontinuousAt_shift_iff {γ : RawTrajectory d N} {s : ℝ≥0} {i : Fin N}
    {t : ℝ≥0} (hleft : VelocityLeftContinuousAt γ i (t + s)) :
    VelocityDiscontinuousAt (shiftTrajectory γ s) i t ↔ VelocityDiscontinuousAt γ i (t + s) :=
  not_congr (velocityContinuousAt_shift_iff hleft)

theorem continuous_trajectoryPosition_shift {γ : RawTrajectory d N} {s : ℝ≥0} {i : Fin N}
    (h : Continuous (trajectoryPosition γ i)) :
    Continuous (trajectoryPosition (shiftTrajectory γ s) i) :=
  h.comp (continuous_add_const s)

theorem hasOutgoingPhasePairAt_shift_iff (γ : RawTrajectory d N) (s : ℝ≥0) (i j : Fin N)
    (t : ℝ≥0) (z : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :
    HasOutgoingPhasePairAt (shiftTrajectory γ s) i j t z ↔
      HasOutgoingPhasePairAt γ i j (t + s) z :=
  tendsto_shift_right_iff (fun u => (γ u i, γ u j)) s t (𝓝 z)

theorem exactlyDiscontinuousPairAt_shift_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s : ℝ≥0) (t : ℝ≥0) (i j : Fin N) :
    ExactlyDiscontinuousPairAt (shiftTrajectory γ s) t i j ↔
      ExactlyDiscontinuousPairAt γ (t + s) i j := by
  constructor
  · intro h
    exact ⟨h.distinct,
      (velocityDiscontinuousAt_shift_iff (adm.velocityLeftContinuous i (t + s))).mp h.first,
      (velocityDiscontinuousAt_shift_iff (adm.velocityLeftContinuous j (t + s))).mp h.second,
      fun k => (velocityDiscontinuousAt_shift_iff
        (adm.velocityLeftContinuous k (t + s))).symm.trans (h.only k)⟩
  · intro h
    exact ⟨h.distinct,
      (velocityDiscontinuousAt_shift_iff (adm.velocityLeftContinuous i (t + s))).mpr h.first,
      (velocityDiscontinuousAt_shift_iff (adm.velocityLeftContinuous j (t + s))).mpr h.second,
      fun k => (velocityDiscontinuousAt_shift_iff
        (adm.velocityLeftContinuous k (t + s))).trans (h.only k)⟩

theorem precollisionalAt_shift_iff (ε : ℝ) (γ : RawTrajectory d N) (s t : ℝ≥0) (i j : Fin N)
    (ω : Boltzmann.Velocity d) :
    PrecollisionalAt ε (shiftTrajectory γ s) t i j ω ↔ PrecollisionalAt ε γ (t + s) i j ω :=
  Iff.rfl

theorem collisionAtPair_shift_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s t : ℝ≥0) (i j : Fin N) (ω : Boltzmann.Velocity d) :
    CollisionAtPair ε (shiftTrajectory γ s) t i j ω ↔ CollisionAtPair ε γ (t + s) i j ω := by
  constructor
  · intro h
    exact ⟨h.precollisional, (exactlyDiscontinuousPairAt_shift_iff adm s t i j).mp h.discontinuities,
      (hasOutgoingPhasePairAt_shift_iff γ s i j t _).mp h.outgoing⟩
  · intro h
    exact ⟨h.precollisional, (exactlyDiscontinuousPairAt_shift_iff adm s t i j).mpr h.discontinuities,
      (hasOutgoingPhasePairAt_shift_iff γ s i j t _).mpr h.outgoing⟩

theorem collisionAt_shift_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s t : ℝ≥0) :
    CollisionAt ε (shiftTrajectory γ s) t ↔ CollisionAt ε γ (t + s) := by
  constructor
  · rintro ⟨i, j, ω, h⟩
    exact ⟨i, j, ω, (collisionAtPair_shift_iff adm s t i j ω).mp h⟩
  · rintro ⟨i, j, ω, h⟩
    exact ⟨i, j, ω, (collisionAtPair_shift_iff adm s t i j ω).mpr h⟩

theorem particlePairCollisionAt_shift_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s t : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt ε (shiftTrajectory γ s) t pair ↔
      ParticlePairCollisionAt ε γ (t + s) pair := by
  constructor
  · rintro ⟨i, j, ω, hpair, h⟩
    exact ⟨i, j, ω, hpair, (collisionAtPair_shift_iff adm s t i j ω).mp h⟩
  · rintro ⟨i, j, ω, hpair, h⟩
    exact ⟨i, j, ω, hpair, (collisionAtPair_shift_iff adm s t i j ω).mpr h⟩

theorem particlePairPrecollisionalAt_shift_iff (ε : ℝ) (γ : RawTrajectory d N) (s t : ℝ≥0)
    (pair : DistinctParticlePair N) :
    ParticlePairPrecollisionalAt ε (shiftTrajectory γ s) t pair ↔
      ParticlePairPrecollisionalAt ε γ (t + s) pair :=
  Iff.rfl

theorem velocityDiscontinuityTimes_shift {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s : ℝ≥0) :
    velocityDiscontinuityTimes (shiftTrajectory γ s) =
      (fun u : ℝ≥0 => u + s) ⁻¹' velocityDiscontinuityTimes γ := by
  ext t
  simp only [velocityDiscontinuityTimes, Set.mem_ofPred_eq, Set.mem_preimage]
  exact exists_congr fun i => velocityDiscontinuousAt_shift_iff (adm.velocityLeftContinuous i (t + s))

theorem particleFreeFlightOn_shift {γ : RawTrajectory d N} {i : Fin N} {T : Set ℝ≥0}
    (h : ParticleFreeFlightOn γ i T) (s : ℝ≥0) :
    ParticleFreeFlightOn (shiftTrajectory γ s) i ((fun u : ℝ≥0 => u + s) ⁻¹' T) := by
  obtain ⟨x₀, v, hpos, hvel⟩ := h
  refine ⟨x₀ + (s : ℝ) • v, v, ?_, ?_⟩
  · intro u hu
    have := hpos hu
    rw [trajectoryPosition_shift]
    show trajectoryPosition γ i (u + s) = x₀ + (s : ℝ) • v + (u : ℝ) • v
    rw [this]
    simp only [NNReal.coe_add, add_smul]
    abel
  · intro u hu
    exact hvel hu

theorem particleFreeFlightOn_mono {γ : RawTrajectory d N} {i : Fin N} {T T' : Set ℝ≥0}
    (h : ParticleFreeFlightOn γ i T) (hsub : T' ⊆ T) : ParticleFreeFlightOn γ i T' := by
  obtain ⟨x₀, v, hpos, hvel⟩ := h
  exact ⟨x₀, v, hpos.mono hsub, hvel.mono hsub⟩

theorem piecewiseAffineParticle_shift {γ : RawTrajectory d N} {i : Fin N}
    (h : PiecewiseAffineParticle γ i) (s : ℝ≥0) :
    PiecewiseAffineParticle (shiftTrajectory γ s) i := by
  obtain ⟨B, hB, hflight⟩ := h
  refine ⟨(fun u : ℝ≥0 => u + s) ⁻¹' B, isDiscrete_preimage_add_const hB s, ?_⟩
  intro a b hab hdisj
  have hdisj' : Disjoint (Set.Ioo (a + s) (b + s)) B := by
    rw [Set.disjoint_left]
    intro w hw hwB
    have hs : s ≤ w := le_of_lt (lt_of_le_of_lt (le_add_self : s ≤ a + s) hw.1)
    have hmem : w - s ∈ Set.Ioo a b := by
      constructor
      · exact lt_tsub_of_add_lt_right hw.1
      · exact (tsub_lt_iff_right hs).mpr hw.2
    have hpre : w - s ∈ (fun u : ℝ≥0 => u + s) ⁻¹' B := by
      show w - s + s ∈ B
      rw [tsub_add_cancel_of_le hs]
      exact hwB
    exact Set.disjoint_left.mp hdisj hmem hpre
  have := particleFreeFlightOn_shift
    (hflight (a + s) (b + s) ((add_lt_add_iff_right s).mpr hab) hdisj') s
  refine particleFreeFlightOn_mono this ?_
  intro u hu
  show u + s ∈ Set.Ioo (a + s) (b + s)
  exact ⟨(add_lt_add_iff_right s).mpr hu.1, (add_lt_add_iff_right s).mpr hu.2⟩

/-- **Admissibility shifts.** -/
theorem admissibleTrajectory_shift {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s : ℝ≥0) :
    AdmissibleTrajectory ε (shiftTrajectory γ s) where
  piecewiseAffine i := piecewiseAffineParticle_shift (adm.piecewiseAffine i) s
  positionContinuous i := continuous_trajectoryPosition_shift (adm.positionContinuous i)
  velocityLeftContinuous i t := velocityLeftContinuousAt_shift (adm.velocityLeftContinuous i (t + s))
  discontinuityTimesDiscrete := by
    rw [velocityDiscontinuityTimes_shift adm s]
    exact isDiscrete_preimage_add_const adm.discontinuityTimesDiscrete s
  collisionLaw t ht := by
    rw [velocityDiscontinuityTimes_shift adm s] at ht
    exact (collisionAt_shift_iff adm s t).mpr (adm.collisionLaw ht)

/-- Free flight at a time shifts. -/
theorem originalFreeFlightAt_shift {γ : RawTrajectory d N} {i : Fin N} {s t : ℝ≥0}
    (h : OriginalFreeFlightAt γ i (t + s)) : OriginalFreeFlightAt (shiftTrajectory γ s) i t := by
  unfold OriginalFreeFlightAt at h ⊢
  have hadd : HasDerivWithinAt (fun u : ℝ => u + (s : ℝ)) 1 (Set.Ici 0) (t : ℝ) :=
    (hasDerivWithinAt_id _ _).add_const _
  have hmaps : Set.MapsTo (fun u : ℝ => u + (s : ℝ)) (Set.Ici 0) (Set.Ici 0) :=
    fun u hu => add_nonneg (Set.mem_Ici.mp hu) (NNReal.coe_nonneg s)
  have h' : HasDerivWithinAt (originalParticleRealTimePath γ i)
      (Boltzmann.velocity (γ (t + s) i), 0) (Set.Ici 0) ((fun u : ℝ => u + (s : ℝ)) (t : ℝ)) := by
    rw [show ((fun u : ℝ => u + (s : ℝ)) (t : ℝ)) = ((t + s : ℝ≥0) : ℝ) from
      (NNReal.coe_add t s).symm]
    exact h
  have hcomp := h'.scomp (t : ℝ) hadd hmaps
  rw [one_smul] at hcomp
  refine hcomp.congr ?_ ?_
  · intro u hu
    show γ (Real.toNNReal u + s) i = originalParticleRealTimePath γ i (u + s)
    unfold originalParticleRealTimePath
    rw [Real.toNNReal_add (Set.mem_Ici.mp hu) (NNReal.coe_nonneg s), Real.toNNReal_coe]
  · show γ (Real.toNNReal (t : ℝ) + s) i = originalParticleRealTimePath γ i ((t : ℝ) + s)
    unfold originalParticleRealTimePath
    rw [Real.toNNReal_add (NNReal.coe_nonneg t) (NNReal.coe_nonneg s), Real.toNNReal_coe,
      Real.toNNReal_coe]

/-! ## The E-certificate shifts -/

/-- For the constant-true E-rule, the collision gate is pre-collisionality. -/
theorem modifiedCollisionEnabledAt_extended_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (t : ℝ≥0) (pair : DistinctParticlePair N) :
    ModifiedCollisionEnabledAt (extendedGoverningProperty d N ε) γ adm t pair ↔
      ParticlePairPrecollisionalAt ε γ t pair := by
  unfold ModifiedCollisionEnabledAt
  simp

theorem modifiedParticleEnabledAt_extended_shift_iff {ε : ℝ} {γ : RawTrajectory d N}
    (adm : AdmissibleTrajectory ε γ) (s : ℝ≥0) (i : Fin N) (t : ℝ≥0) :
    ModifiedParticleEnabledAt (extendedGoverningProperty d N ε) (shiftTrajectory γ s)
        (admissibleTrajectory_shift adm s) i t ↔
      ModifiedParticleEnabledAt (extendedGoverningProperty d N ε) γ adm i (t + s) := by
  unfold ModifiedParticleEnabledAt
  refine exists_congr fun j => exists_congr fun hij => ?_
  rw [modifiedCollisionEnabledAt_extended_iff, modifiedCollisionEnabledAt_extended_iff]
  exact particlePairPrecollisionalAt_shift_iff ε γ s t _

/-- **The time shift of an E-certificate is an E-certificate from the shifted
point.**  This is the time-homogeneity of Definition 4.1 behind the semigroup
law of Proposition 4.5(3). -/
def ExtendedDynamicsCertificate.shift {ε : ℝ} {z0 : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε z0) (s : ℝ≥0) :
    ExtendedDynamicsCertificate ε (c.trajectory s) where
  dimension_at_least_two := c.dimension_at_least_two
  diameter_positive := c.diameter_positive
  trajectory := shiftTrajectory c.trajectory s
  admissible := admissibleTrajectory_shift c.admissible s
  initial := by
    show c.trajectory (0 + s) = c.trajectory s
    rw [zero_add]
  collision_iff_enabled t pair := by
    rw [particlePairCollisionAt_shift_iff c.admissible s t pair,
      modifiedCollisionEnabledAt_extended_iff, particlePairPrecollisionalAt_shift_iff,
      c.collision_iff_enabled (t + s) pair, modifiedCollisionEnabledAt_extended_iff]
  freeFlight i t hne := by
    rw [modifiedParticleEnabledAt_extended_shift_iff c.admissible s i t] at hne
    exact originalFreeFlightAt_shift (c.freeFlight i (t + s) hne)

@[simp]
theorem ExtendedDynamicsCertificate.shift_trajectory {ε : ℝ} {z0 : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε z0) (s t : ℝ≥0) :
    (c.shift s).trajectory t = c.trajectory (t + s) :=
  rfl

end

end Boltzmann.HardSphere
