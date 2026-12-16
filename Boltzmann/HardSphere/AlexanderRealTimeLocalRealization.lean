module

public import Boltzmann.HardSphere.BFKRealTimeOriginalTrajectory

/-!
# Genuine local original charts imply real-time original laws

This is a local-to-global kernel for actual real-time phase paths. Every
observation time has a neighborhood on which the path really equals a
translated positive-time part of a literal original trajectory. The chart
origin lies strictly before the observation time, so the original
within-derivative is an ordinary derivative there.

All primitive laws are transferred: incoming values, left continuity,
velocity discontinuities, oriented contact triggers, actual strict-right
limits, nonoverlap and the pointwise free-flight equation. The chart
hypothesis is an interface for a later constructed two-sided path, not an
assertion of all-real-time existence or an external theorem assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

private theorem continuousAt_shifted_toNNReal_iff
    {Y : Type*} [TopologicalSpace Y] (f : ℝ≥0 → Y)
    {a t : ℝ} (earlier : a < t) :
    ContinuousAt (fun s : ℝ => f (s - a).toNNReal) t ↔
      ContinuousAt f (t - a).toNNReal := by
  have center : a + ((t - a).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr earlier.le)]
    ring
  constructor
  · intro continuous
    have atCenter : ContinuousAt (fun s : ℝ => f (s - a).toNNReal)
        (a + ((t - a).toNNReal : ℝ)) := by
      simpa only [center] using continuous
    have composed := atCenter.comp
      (f := fun u : ℝ≥0 => a + (u : ℝ)) (by fun_prop)
    simpa only [Function.comp_def, add_sub_cancel_left, Real.toNNReal_coe] using composed
  · intro continuous
    exact continuous.comp (f := fun s : ℝ => (s - a).toNNReal) (by fun_prop)

private theorem real_sub_toNNReal_tendsto_right
    {a t : ℝ} (earlier : a < t) :
    Tendsto (fun s : ℝ => (s - a).toNNReal) (𝓝[>] t)
      (𝓝[>] (t - a).toNNReal) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (show ContinuousAt (fun s : ℝ => (s - a).toNNReal) t by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  · apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro s hs
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg (sub_nonneg.mpr earlier.le)).mpr
      (sub_lt_sub_right hs a)

private theorem continuousAt_of_original_local_chart_iff
    {d N : ℕ} {Γ : ℝ → Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    {a t : ℝ} (earlier : a < t)
    (chart : Γ =ᶠ[𝓝 t] (fun s => γ (s - a).toNNReal)) (i : Fin N) :
    ContinuousAt (fun s => (Γ s i).2) t ↔
      VelocityContinuousAt γ i (t - a).toNNReal := by
  have same : (fun s => (Γ s i).2) =ᶠ[𝓝 t]
      (fun s => (γ (s - a).toNNReal i).2) := by
    filter_upwards [chart] with s hs
    exact congrArg (fun Z => (Z i).2) hs
  constructor
  · intro continuous
    exact (continuousAt_shifted_toNNReal_iff (fun u => (γ u i).2) earlier).mp
      (continuous.congr_of_eventuallyEq same.symm)
  · intro continuous
    exact ((continuousAt_shifted_toNNReal_iff (fun u => (γ u i).2) earlier).mpr
      continuous).congr_of_eventuallyEq same

/-- An actual original collision transfers through a genuine local chart
to the real-time path, with the same ordered labels, oriented normal,
incoming value, two discontinuities and strict-right reflected limit. -/
theorem OriginalCollisionAtPair.realTime_of_eventuallyEq
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    {γ : RawTrajectory d N} {a t : ℝ} (earlier : a < t)
    (chart : Γ =ᶠ[𝓝 t] (fun s => γ (s - a).toNNReal))
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ (t - a).toNNReal i j ω) :
    RealTimeOriginalCollisionAtPair ε Γ t i j ω := by
  have value : Γ t = γ (t - a).toNNReal := chart.eq_of_nhds
  refine
    { distinct := collision.distinct
      contact := ?_
      firstDiscontinuous := ?_
      secondDiscontinuous := ?_
      outgoing := ?_ }
  · simpa only [value, Boltzmann.position] using collision.contact
  · intro continuous
    exact collision.firstDiscontinuous
      ((continuousAt_of_original_local_chart_iff earlier chart i).mp continuous)
  · intro continuous
    exact collision.secondDiscontinuous
      ((continuousAt_of_original_local_chart_iff earlier chart j).mp continuous)
  · have shifted := collision.outgoing.comp (real_sub_toNNReal_tendsto_right earlier)
    have same : (fun s : ℝ => (γ (s - a).toNNReal i, γ (s - a).toNNReal j)) =ᶠ[𝓝[>] t]
        (fun s => (Γ s i, Γ s j)) := by
      filter_upwards [chart.filter_mono nhdsWithin_le_nhds] with s hs
      exact congrArg (fun Z => (Z i, Z j)) hs.symm
    have actual := Filter.Tendsto.congr' same shifted
    simpa only [← value] using actual

private theorem original_local_chart_laws
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) {a t : ℝ} (earlier : a < t)
    (chart : Γ =ᶠ[𝓝 t] (fun s => γ (s - a).toNNReal)) :
    Boltzmann.Nonoverlap ε (Γ t) ∧
    (∀ i, ContinuousAt (fun s => (Γ s i).1) t) ∧
    (∀ i, ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t) ∧
    (∀ i j ω, i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
      RealTimeOriginalCollisionAtPair ε Γ t i j ω) ∧
    (∀ i, RealTimeOriginalParticleCollisionAt ε Γ i t ↔
      ¬ ContinuousAt (fun s => (Γ s i).2) t) ∧
    (∀ i, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
      HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t) := by
  have value : Γ t = γ (t - a).toNNReal := chart.eq_of_nhds
  have samePhase (i : Fin N) : (fun s => Γ s i) =ᶠ[𝓝 t]
      (fun s => γ (s - a).toNNReal i) := by
    filter_upwards [chart] with s hs
    exact congrFun hs i
  have samePosition (i : Fin N) : (fun s => (Γ s i).1) =ᶠ[𝓝 t]
      (fun s => (γ (s - a).toNNReal i).1) := by
    filter_upwards [samePhase i] with s hs
    exact congrArg Prod.fst hs
  have sameVelocity (i : Fin N) : (fun s => (Γ s i).2) =ᶠ[𝓝 t]
      (fun s => (γ (s - a).toNNReal i).2) := by
    filter_upwards [samePhase i] with s hs
    exact congrArg Prod.snd hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [value] using original.remainsNonoverlapping (t - a).toNNReal
  · intro i
    have shifted : Continuous (fun s : ℝ => (γ (s - a).toNNReal i).1) :=
      (original.positionContinuous i).comp (by fun_prop)
    exact shifted.continuousAt.congr_of_eventuallyEq (samePosition i)
  · intro i
    have shifted : ContinuousWithinAt (fun s : ℝ => (γ (s - a).toNNReal i).2)
        (Iic t) t :=
      (original.velocityLeftContinuous i (t - a).toNNReal).comp
        (f := fun s : ℝ => (s - a).toNNReal)
        (show ContinuousWithinAt (fun s : ℝ => (s - a).toNNReal) (Iic t) t by fun_prop)
        (by intro s hs; exact Real.toNNReal_mono (sub_le_sub_right hs a))
    exact shifted.congr_of_eventuallyEq ((sameVelocity i).filter_mono nhdsWithin_le_nhds)
      (congrArg (fun Y => (Y i).2) value)
  · intro i j ω distinct contact
    have sourceContact : ContactAtNormal ε (γ (t - a).toNNReal i).1
        (γ (t - a).toNNReal j).1 ω := by
      simpa only [value] using contact
    exact (original.contact_is_collision distinct sourceContact).realTime_of_eventuallyEq
      earlier chart
  · intro i
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      have sourceDiscontinuous : VelocityDiscontinuousAt γ i (t - a).toNNReal := by
        intro continuous
        exact discontinuous
          ((continuousAt_of_original_local_chart_iff earlier chart i).mpr continuous)
      obtain ⟨j, ω, collision⟩ :=
        (original.particleCollision_iff_velocityDiscontinuous i (t - a).toNNReal).mpr
          sourceDiscontinuous
      exact ⟨j, ω, collision.realTime_of_eventuallyEq earlier chart⟩
  · intro i noCollision
    have sourceNoCollision : ¬ OriginalParticleCollisionAt ε γ i (t - a).toNNReal := by
      rintro ⟨j, ω, collision⟩
      exact noCollision ⟨j, ω, collision.realTime_of_eventuallyEq earlier chart⟩
    have positive : 0 < t - a := sub_pos.mpr earlier
    have sourceFlight := original.freeFlight i (t - a).toNNReal sourceNoCollision
    have sourceFlight' : HasDerivWithinAt (originalParticleRealTimePath γ i)
        ((γ (t - a).toNNReal i).2, 0) (Ici 0) (t - a) := by
      simpa only [OriginalFreeFlightAt, Real.coe_toNNReal _ positive.le, Boltzmann.velocity]
        using sourceFlight
    have ordinary := sourceFlight'.hasDerivAt (Ici_mem_nhds positive)
    have timeDerivative : HasDerivAt (fun s : ℝ => s - a) 1 t :=
      (hasDerivAt_id t).sub_const a
    have shifted := ordinary.scomp t timeDerivative
    simp only [one_smul] at shifted
    have actual := shifted.congr_of_eventuallyEq (samePhase i)
    simpa only [← value] using actual

/-- A real-time phase path locally realized by actual positive-time
original trajectories satisfies every literal real-time original law.
The chart equality is genuine neighborhood equality, not equality of
collision counts or a certificate of the desired real-time conclusion. -/
theorem realTimeOriginalHardSphereTrajectory_of_local_original_charts
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (charts : ∀ t : ℝ, ∃ a : ℝ, a < t ∧
      ∃ (Z : Boltzmann.Configuration d N) (γ : RawTrajectory d N),
        OriginalHardSphereTrajectory ε Z γ ∧
          Γ =ᶠ[𝓝 t] (fun s => γ (s - a).toNNReal)) :
    RealTimeOriginalHardSphereTrajectory ε Γ := by
  have laws (t : ℝ) :
      Boltzmann.Nonoverlap ε (Γ t) ∧
      (∀ i, ContinuousAt (fun s => (Γ s i).1) t) ∧
      (∀ i, ContinuousWithinAt (fun s => (Γ s i).2) (Iic t) t) ∧
      (∀ i j ω, i ≠ j → ContactAtNormal ε (Γ t i).1 (Γ t j).1 ω →
        RealTimeOriginalCollisionAtPair ε Γ t i j ω) ∧
      (∀ i, RealTimeOriginalParticleCollisionAt ε Γ i t ↔
        ¬ ContinuousAt (fun s => (Γ s i).2) t) ∧
      (∀ i, ¬ RealTimeOriginalParticleCollisionAt ε Γ i t →
        HasDerivAt (fun s => Γ s i) ((Γ t i).2, 0) t) := by
    obtain ⟨a, earlier, Z, γ, original, chart⟩ := charts t
    exact original_local_chart_laws original earlier chart
  exact
    { remainsNonoverlapping := fun t => (laws t).1
      positionContinuous := fun i => continuous_iff_continuousAt.mpr
        (fun t => (laws t).2.1 i)
      velocityLeftContinuous := fun i t => (laws t).2.2.1 i
      contact_is_collision := fun {t i j ω} distinct contact =>
        (laws t).2.2.2.1 i j ω distinct contact
      particleCollision_iff_velocityDiscontinuous := fun i t => (laws t).2.2.2.2.1 i
      freeFlight := fun i t => (laws t).2.2.2.2.2 i }

/-- An arbitrarily far-back cover by genuinely certified restrictions
gives the local charts above, and hence all real-time source laws. Each
restriction is an actual suffix of the same real-time phase path. -/
theorem realTimeOriginalHardSphereTrajectory_of_original_suffixes
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (suffixes : ∀ t : ℝ, ∃ a : ℝ, a < t ∧
      OriginalHardSphereTrajectory ε (Γ a) (realTimeTrajectoryRestrictFrom Γ a)) :
    RealTimeOriginalHardSphereTrajectory ε Γ := by
  apply realTimeOriginalHardSphereTrajectory_of_local_original_charts
  intro t
  obtain ⟨a, earlier, original⟩ := suffixes t
  refine ⟨a, earlier, Γ a, realTimeTrajectoryRestrictFrom Γ a, original, ?_⟩
  filter_upwards [Ioi_mem_nhds earlier] with s hs
  change Γ s = Γ (a + ((s - a).toNNReal : ℝ))
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
  congr 1
  ring

end Boltzmann.HardSphere
