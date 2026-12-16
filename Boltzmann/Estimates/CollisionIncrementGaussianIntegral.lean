module

public import Boltzmann.Estimates.CollisionTimeGaussianKernel
public import Boltzmann.Estimates.CollisionLocalizationIntegral

/-!
# The Gaussian collision integral for spatial increments

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189. The positive collision kernel is absorbed by the decreasing
velocity-energy Gaussian, and the partner Gaussian and full unnormalized
collision sphere are integrated exactly. This is uniform in the incoming
velocity and permits an arbitrary extended nonnegative multiplier.

The four-term coefficient records four polarized difference terms with one
source bound. Its time factor is exactly r^(-1/2), with no spatial cover,
dyadic decomposition, localization exponential, or time-horizon constant.
No density bound, increment estimate, Duhamel comparison, propagation, or
pointwise upgrade of an essential bound is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Kinetic HardSphere
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The full decreasing-energy Gaussian also absorbs the actual positive
collision kernel, uniformly in both velocities and the unit normal. -/
theorem collisionKernel_mul_full_weightDifference_le_time
    {c r delta : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hdelta : delta ≤ -(c * r))
    (v v₁ : Velocity d) (ω : CollisionNormal d) :
    collisionKernel v v₁ ω *
        Real.exp (delta * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      2 / Real.sqrt (c * r) := by
  have hdelta0 : delta ≤ 0 := hdelta.trans (neg_nonpos.mpr (mul_pos hc hr).le)
  have henergy : 0 ≤ ‖v‖ ^ 2 + ‖v₁‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_trans _ (collisionKernel_mul_weightDifference_le_time hc hr hdelta v v₁ ω)
  apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg v v₁ ω)
  apply Real.exp_le_exp.mpr
  linarith [mul_nonpos_of_nonpos_of_nonneg hdelta0 henergy]

/-- Integrate the actual kernel, partner Gaussian, and full sphere, keeping
an arbitrary extended multiplier. Positive base decay is only needed later
to deduce finiteness of the coefficient. -/
theorem lintegral_partnerSphere_gaussian_weightDifference_mul_le
    (betaBase : ℝ) {c r delta : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hdelta : delta ≤ -(c * r)) (v : Velocity d) (D : ℝ≥0∞) :
    (∫⁻ v₁ : Velocity d,
      ∫⁻ ω : CollisionNormal d,
        (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
          ENNReal.ofReal (collisionKernel v v₁ ω *
            Real.exp (delta * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)))) * D
        ∂collisionSphereMeasure d ∂volume) ≤
      collisionLocalizationMass betaBase d *
        ENNReal.ofReal (2 / Real.sqrt (c * r)) * D := by
  calc
    _ ≤ ∫⁻ v₁ : Velocity d,
        ∫⁻ _ω : CollisionNormal d,
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
            (ENNReal.ofReal (2 / Real.sqrt (c * r)) * D)
          ∂collisionSphereMeasure d ∂volume := by
      apply lintegral_mono
      intro v₁
      apply lintegral_mono
      intro ω
      rw [← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal
          (collisionKernel_mul_full_weightDifference_le_time hc hr hdelta v v₁ ω))
        _) D
    _ = _ := by
      rw [lintegral_partnerSphere_gaussian_mul]
      exact (mul_assoc _ _ _).symm

/-- The finite numerical coefficient for four collision difference terms
with one source bound, before the positive-time r^(-1/2) factor. -/
def collisionIncrementGaussianCoefficient (betaBase A c : ℝ) (d : ℕ) : ℝ≥0∞ :=
  4 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal (2 / Real.sqrt c)

/-- Positive partner Gaussian decay makes this coefficient finite. No
finiteness of a density norm or of an increment multiplier is required. -/
theorem collisionIncrementGaussianCoefficient_ne_top
    {betaBase : ℝ} (hbetaBase : 0 < betaBase) (A c : ℝ) :
    collisionIncrementGaussianCoefficient betaBase A c d ≠ ⊤ := by
  unfold collisionIncrementGaussianCoefficient
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hbetaBase))
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Exact separation of the positive-time square-root singularity from
the four-term coefficient; there is no localization or horizon factor. -/
theorem collisionIncrementGaussianCoefficient_mul_time_rpow
    (betaBase A : ℝ) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    4 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
        ENNReal.ofReal (2 / Real.sqrt (c * r)) =
      collisionIncrementGaussianCoefficient betaBase A c d *
        ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) := by
  have hfactor : 2 / Real.sqrt (c * r) =
      (2 / Real.sqrt c) * r ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul hc, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfactor, ENNReal.ofReal_mul (by positivity)]
  unfold collisionIncrementGaussianCoefficient
  exact (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates
