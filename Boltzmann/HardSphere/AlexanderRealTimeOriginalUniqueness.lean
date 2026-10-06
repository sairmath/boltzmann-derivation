module

public import Boltzmann.HardSphere.AlexanderOriginalBackwardUniqueness
public import Boltzmann.HardSphere.AlexanderOriginalUniqueness
public import Boltzmann.HardSphere.BFKRealTimeOriginalTrajectory

/-!
# Uniqueness of literal original trajectories on the whole real line

Forward source uniqueness compares times after the common observation.
Backward source uniqueness compares times before it. Both comparisons
use genuine restricted original paths, including incoming endpoint states;
no separately supplied reversible-flow certificate is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- Two actual all-real-time original trajectories agreeing at one time
agree everywhere. Positive diameter is the only additional physical
assumption; no nonsimultaneity, finiteness or group structure is supplied. -/
theorem RealTimeOriginalHardSphereTrajectory.trajectory_eq_of_eq_at
    {d N : ℕ} {ε : ℝ} {Γ Η : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (other : RealTimeOriginalHardSphereTrajectory ε Η)
    (hε : 0 < ε) (a : ℝ) (state : Γ a = Η a) : Γ = Η := by
  funext t
  by_cases later : a ≤ t
  · have otherStart := other.restrictFrom a
    rw [← state] at otherStart
    have paths := (original.restrictFrom a).trajectory_eq otherStart hε
    have endpoint := congrFun paths (t - a).toNNReal
    have clock : a + ((t - a).toNNReal : ℝ) = t := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr later)]
      ring
    change Γ (a + ((t - a).toNNReal : ℝ)) = Η (a + ((t - a).toNNReal : ℝ)) at endpoint
    simpa only [clock] using endpoint
  · have earlier : t ≤ a := le_of_not_ge later
    apply (original.restrictFrom t).initial_eq_of_eq_at (other.restrictFrom t)
      hε (a - t).toNNReal
    have clock : t + ((a - t).toNNReal : ℝ) = a := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr earlier)]
      ring
    change Γ (t + ((a - t).toNNReal : ℝ)) = Η (t + ((a - t).toNNReal : ℝ))
    simpa only [clock] using state

end Boltzmann.HardSphere
