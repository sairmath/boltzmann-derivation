module

public import Boltzmann.Estimates.GaussianCollisionMoment

/-!
# Exponentially tilted Gaussian first velocity moment

This is a finite-dimensional analytic prerequisite for exponentially
weighted collision estimates toward the source Maxwellian bound, not a
collision estimate, a solution construction, or a Bol-norm propagation
theorem. Source context: Definition 1.4 and Theorem 1, printed pages 5--7,
and Proposition A.1 with its complete proof, printed pages 188--189 of the
locked arXiv:2408.07818v3 paper.

The integral uses the existing velocity-space volume measure and the
literal weight exp(2*c*norm(v) - b*norm(v)^2). Completing the square bounds
it by a finite constant times the already proved first Gaussian moment
at b/2. Only b > 0 is required; c is an arbitrary real number. Finiteness
is proved for the actual nonnegative extended-real integral, before any
conversion to a real integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

private theorem linear_sub_quadratic_le_half {b : ℝ} (hb : 0 < b)
    (c x : ℝ) :
    2 * c * x - b * x ^ 2 ≤ 2 * c ^ 2 / b - (b / 2) * x ^ 2 := by
  apply (mul_le_mul_iff_left₀ hb).mp
  have cancel : (2 * c ^ 2 / b) * b = 2 * c ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hb)
  nlinarith [sq_nonneg (b * x - 2 * c)]

/-- The actual exponentially tilted first velocity moment is dominated
by a constant multiple of the first Gaussian moment at half the weight. -/
theorem norm_mul_exponentialGaussian_le_half {d : ℕ} {b : ℝ}
    (hb : 0 < b) (c : ℝ) (v : Boltzmann.Velocity d) :
    ‖v‖ * Real.exp (2 * c * ‖v‖ - b * ‖v‖ ^ 2) ≤
      Real.exp (2 * c ^ 2 / b) *
        (‖v‖ * Real.exp (-(b / 2) * ‖v‖ ^ 2)) := by
  calc
    _ ≤ ‖v‖ * Real.exp (2 * c ^ 2 / b - (b / 2) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (linear_sub_quadratic_le_half hb c ‖v‖))
        (norm_nonneg v)
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      simp only [neg_mul]
      ring

/-- Real integrability follows from the proved Gaussian first moment;
there is no additional growth or finiteness premise. -/
theorem integrable_norm_mul_exponentialGaussian {d : ℕ} {b : ℝ}
    (hb : 0 < b) (c : ℝ) :
    Integrable (fun v : Boltzmann.Velocity d ↦
      ‖v‖ * Real.exp (2 * c * ‖v‖ - b * ‖v‖ ^ 2)) volume := by
  apply ((Boltzmann.Estimates.integrable_norm_mul_gaussian (d := d)
    (half_pos hb)).const_mul (Real.exp (2 * c ^ 2 / b))).mono_nonneg
    (by fun_prop)
  · exact Filter.Eventually.of_forall fun v ↦
      mul_nonneg (norm_nonneg v) (Real.exp_nonneg _)
  · exact Filter.Eventually.of_forall (norm_mul_exponentialGaussian_le_half hb c)

/-- The literal nonnegative exponential-Gaussian first moment over the
existing d-dimensional velocity volume measure. -/
def exponentialGaussianFirstMoment (b c : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ v : Boltzmann.Velocity d,
    ENNReal.ofReal (‖v‖ * Real.exp (2 * c * ‖v‖ - b * ‖v‖ ^ 2)) ∂volume

/-- Positive Gaussian weight makes the actual extended-real moment finite,
for arbitrary real tilt c and every finite dimension, including zero. -/
theorem exponentialGaussianFirstMoment_ne_top {b c : ℝ} {d : ℕ}
    (hb : 0 < b) : exponentialGaussianFirstMoment b c d ≠ ⊤ := by
  have integrable := integrable_norm_mul_exponentialGaussian (d := d) hb c
  have finite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun v : Boltzmann.Velocity d ↦
      mul_nonneg (norm_nonneg v)
        (Real.exp_nonneg (2 * c * ‖v‖ - b * ‖v‖ ^ 2)))).mp
      integrable.hasFiniteIntegral
  exact finite.ne

end Boltzmann.Kinetic

end
