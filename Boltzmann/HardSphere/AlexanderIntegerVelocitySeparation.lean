module

public import Boltzmann.HardSphere.AlexanderVelocityDiagonal
public import Boltzmann.HardSphere.AlexanderOriginalRealTimeVolume

/-!
# Actual velocity separation at every integer observation

The proved physical real-time volume law pulls back the null equal-velocity
diagonals. A COUNTABLE intersection gives simultaneous separation at every
positive, zero and negative integer observation. Genuine original uniqueness
then transfers this property to every actual real-time trajectory through
almost every physical initial state. No statement for ALL real times or
certification of the stationary fallback is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- At each fixed real time, almost every physical initial state has
distinct actual particle velocities, by the proved volume-law pullback. -/
theorem alexanderOriginalRealTimeFlow_distinctVelocities_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (t : ℝ) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      AlexanderDistinctVelocities (alexanderOriginalRealTimeFlow positive t Z) := by
  have base : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε), AlexanderDistinctVelocities Y :=
    ae_restrict_of_ae (alexander_distinctVelocities_ae (by omega))
  obtain ⟨measurable, preserves⟩ :=
    aemeasurable_map_alexanderOriginalRealTimeFlow (N := N) dimension positive t
  have pushed : ∀ᵐ Y : Boltzmann.Configuration d N
      ∂Measure.map (alexanderOriginalRealTimeFlow positive t)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)), AlexanderDistinctVelocities Y := by
    rw [preserves]
    exact base
  exact ae_of_ae_map measurable pushed

/-- One common full-measure source set separates velocities at EVERY
integer time, including the past. Only countably many AE sets are used. -/
theorem alexanderOriginalRealTimeFlow_integer_distinctVelocities_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ n : ℤ, AlexanderDistinctVelocities
        (alexanderOriginalRealTimeFlow positive (n : ℝ) Z) :=
  ae_all_iff.mpr fun n =>
    alexanderOriginalRealTimeFlow_distinctVelocities_ae dimension positive (n : ℝ)

/-- The common AE set is chosen BEFORE quantifying over original
trajectories. Actual uniqueness, not mere AE equality of arbitrary maps,
transfers the same integer-time conclusion to every such trajectory. -/
theorem realTimeOriginalHardSphereTrajectory_integer_distinctVelocities_ae
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ Γ : ℝ → Boltzmann.Configuration d N,
        RealTimeOriginalHardSphereTrajectory ε Γ → Γ 0 = Z →
          ∀ n : ℤ, AlexanderDistinctVelocities (Γ (n : ℝ)) := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) dimension positive,
    alexanderOriginalRealTimeFlow_integer_distinctVelocities_ae (N := N) dimension positive]
    with Z constructed separated
  intro Γ original initial
  have same : Γ = (fun t => alexanderOriginalRealTimeFlow positive t Z) :=
    original.trajectory_eq_of_eq_at constructed positive 0
      (initial.trans (alexanderOriginalRealTimeFlow_zero positive Z).symm)
  simpa only [same] using separated

end Boltzmann.HardSphere
