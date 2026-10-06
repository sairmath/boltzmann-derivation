module

public import Boltzmann.Estimates.Section14InputNeighborhoodEnvelope
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The actual spatial derivative controls the P14.5 input perturbation -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates
open Classical Kinetic Set
noncomputable section

/-- Mean value on the actual unit displacement ball bounds an input
increment by its true spatial derivative's summable neighborhood envelope.
No derivative continuity or increment bound is a premise. Consumer: the
original diameter-perturbed bottom inputs in P14.5, then P6.1/Theorem 1. -/
theorem section14_input_sub_le_derivativeEnvelope {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (differentiable : ∀ v : Velocity d, Differentiable ℝ (fun x : Position d => input (x,v)))
    (finite : bolNormReal beta (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) ≠ ⊤)
    (x y : Position d) (v : Velocity d) (near : ‖y-x‖ ≤ 1) :
    |input (y,v)-input (x,v)| ≤ ‖y-x‖ * section14InputNeighborhoodEnvelope beta
      (fun z : PhasePoint d => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖) (x,v) := by
  let G : PhasePoint d → ℝ := fun z => ‖fderiv ℝ (fun x : Position d => input (x,z.2)) z.1‖
  have derivative : ∀ z ∈ Metric.closedBall x (1 : ℝ),
      HasFDerivWithinAt (fun z : Position d => input (z,v))
        (fderiv ℝ (fun z : Position d => input (z,v)) z) (Metric.closedBall x 1) z :=
    fun z _ => ((differentiable v z).hasFDerivAt).hasFDerivWithinAt
  have bound : ∀ z ∈ Metric.closedBall x (1 : ℝ),
      ‖fderiv ℝ (fun z : Position d => input (z,v)) z‖ ≤ section14InputNeighborhoodEnvelope beta G (x,v) := by
    intro z hz
    simpa only [G, abs_of_nonneg (norm_nonneg _)] using
      section14_input_nearby_le_envelope finite x z v (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
  have estimate := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    derivative bound (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using near)
  simpa only [Real.norm_eq_abs, mul_comm] using estimate

end
end Boltzmann.Estimates
