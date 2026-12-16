module

public import Boltzmann.Estimates.CollisionCharacteristicContinuity

/-!
# Same-density mild-to-classical bridge with discharged collision continuity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The actual Gaussian and spatial Lipschitz controls derive collision
continuity from the same density's characteristic continuity. The existing
within-closed-interval FTC then gives the genuine characteristic derivative.

All hypotheses below describe the specified density or its already proved
mild equation. Desired collision continuity is not a premise. The finite
wrapper keeps the same q, exact initial equality and physical time interval.
No outside-time derivative, every-point spatial differentiability or general
weak/classical solution equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- With actual Gaussian decay and spatial Lipschitz control, the SAME mild
density is interval-classical; genuine collision continuity is proved first. -/
theorem IntervalMildBoltzmannSolution.to_finiteIntervalClassical_of_pointwise_gaussian
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d} (solution : IntervalMildBoltzmannSolution T initial f)
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    {K : Boltzmann.Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T)) :
    FiniteIntervalClassicalBoltzmannSolution T initial f where
  equation := solution.to_intervalClassical_of_characteristicContinuous
    (continuousOn_intervalCharacteristicCollision_of_pointwise_gaussian
      solution.collision_finite hf hb source spatial time)
  measurable_on_interval := hf
  finite_on_interval s hs z := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (source s hs z)

/-- A fixed positive Gaussian weight can be removed from a spatial
Lipschitz bound with its exact velocity-dependent coefficient. -/
theorem lipschitzWith_density_toReal_of_weighted
    {d : ℕ} {b : ℝ} {f : NonnegativePhaseDensity d} {K : ℝ≥0}
    (spatial : ∀ v : Boltzmann.Velocity d, LipschitzWith K
      (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal))
    (v : Boltzmann.Velocity d) :
    LipschitzWith (‖(Real.exp (b * ‖v‖ ^ 2))⁻¹‖₊ * K)
      (fun x : Boltzmann.Position d ↦ (f (x, v)).toReal) := by
  have h := (lipschitzWith_smul (β := ℝ) (Real.exp (b * ‖v‖ ^ 2))⁻¹).comp (spatial v)
  simpa only [Function.comp_def, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using h

end

end Boltzmann.Kinetic
