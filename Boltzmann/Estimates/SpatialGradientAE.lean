module

public import Boltzmann.Kinetic.BolNorm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Genuine spatial derivatives of a weighted Lipschitz density, almost everywhere

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the actual Euclidean spatial gradient in (1.17) and
the final differentiated-equation sentence on page 189.

The already-established candidate weighted spatial Lipschitz field gives
an actual classical spatial derivative almost everywhere by Rademacher,
separately at EVERY velocity. The positive fixed-velocity Maxwellian
factor is inverted to obtain the derivative of the real density itself.
The Euclidean Riesz isometry gives the actual gradient and its exact
weighted norm cap. Explicit `HasFDerivAt` and `HasGradientAt` witnesses
are retained on the same AE event BEFORE the derivative norm is bounded;
the totalized-zero convention at nondifferentiable points is not used.

This is NOT an everywhere differentiability assertion, a weak-gradient
identification for the original exceptional representative, a differentiated
collision/Duhamel equation, or a gradient Bol-norm estimate. A bound uniform
in position is not a summable lattice-cell bound. Those remain separate
analytic prerequisites for the gradient half of (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The specified weighted spatially Lipschitz density has genuine actual
Fréchet and Euclidean gradient witnesses at spatial-AE points for EVERY
velocity, together with the exact weighted gradient norm cap. No spatial
differentiability premise is added, and no original representative is changed. -/
theorem forall_velocity_ae_spatial_hasFDerivAt_hasGradientAt_weighted_norm_le_of_lipschitz
    {d : ℕ} {q : NonnegativePhaseDensity d} {b : ℝ} {K : ℝ≥0}
    (spatial : ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦
        Real.exp (b * ‖v‖ ^ 2) * (q (x, v)).toReal)) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      HasFDerivAt (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal)
        (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x) x ∧
      HasGradientAt (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal)
        (gradient (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x) x ∧
      Real.exp (b * ‖v‖ ^ 2) *
        ‖gradient (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x‖ ≤ (K : ℝ) := by
  intro v
  filter_upwards [(spatial v).ae_differentiableAt
    (μ := (volume : Measure (Boltzmann.Position d)))] with x hx
  have hdiff : DifferentiableAt ℝ (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x := by
    have h := hx.const_mul (Real.exp (b * ‖v‖ ^ 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using h
  refine ⟨hdiff.hasFDerivAt, hdiff.hasGradientAt, ?_⟩
  have hweighted : HasFDerivAt
      (fun y : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (q (y, v)).toReal)
      (Real.exp (b * ‖v‖ ^ 2) •
        fderiv ℝ (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x) x :=
    hdiff.hasFDerivAt.const_mul (Real.exp (b * ‖v‖ ^ 2))
  have hbound := hweighted.le_of_lipschitz (spatial v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbound
  have hnorm :
      ‖gradient (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x‖ =
        ‖fderiv ℝ (fun y : Boltzmann.Position d ↦ (q (y, v)).toReal) x‖ :=
    (InnerProductSpace.toDual ℝ (Boltzmann.Position d)).symm.norm_map _
  rw [hnorm]
  exact hbound

end

end Boltzmann.Estimates
