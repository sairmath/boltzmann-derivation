module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Positive-radius scaling of the native homogeneous radial integral


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The actual scalar change of variables `r = epsilon * R`
transports the positive ray `R > 1` to `r > epsilon`. Its native real
Jacobian is `epsilon`, so the literal real-power radial weight transforms
with the factor `epsilon ^ ((d : ℝ) - 1)`.

The complete nonnegative test is retained, even when its lower integral
is infinite. The one-dimensional Jacobian theorem permits an arbitrary
test, without a measurability assumption. The scalar equality is valid
for every natural d because its exponents are real, with no truncated
subtraction; it does not assert a lower-dimensional physical formula,
source law, or prescribed-height conditional identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PositiveRadiusHomogeneousScaling

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Exact native positive-radius dilation, retaining the SAME arbitrary
nonnegative test and the literal real exponents, without any finiteness
or measurability premise on the test. -/
theorem lintegral_positive_radius_scale (d : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) (P : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) *
        (∫⁻ R : ℝ in Ioi 1,
          ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * P (epsilon * R)) =
      ∫⁻ r : ℝ in Ioi epsilon,
        ENNReal.ofReal (r ^ ((d : ℝ) - 2)) * P r := by
  have dilationImage : (fun R : ℝ => epsilon * R) '' Ioi 1 = Ioi epsilon := by
    ext r
    constructor
    · rintro ⟨R, hR, rfl⟩
      simpa only [mul_one, Set.mem_Ioi] using mul_lt_mul_of_pos_left hR he
    · intro hr
      refine ⟨r / epsilon, ?_, mul_div_cancel₀ r he.ne'⟩
      exact (lt_div_iff₀ he).mpr (by simpa only [one_mul, Set.mem_Ioi] using hr)
  have derivative : ∀ R ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun R : ℝ => epsilon * R) epsilon (Ioi 1) R := by
    intro R _
    exact (hasDerivAt_const_mul epsilon).hasDerivWithinAt
  have injection : InjOn (fun R : ℝ => epsilon * R) (Ioi 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ he.ne' h
  have substitution := lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi derivative injection
    (fun r : ℝ => ENNReal.ofReal (r ^ ((d : ℝ) - 2)) * P r)
  rw [dilationImage] at substitution
  have epsilonPower : epsilon * epsilon ^ ((d : ℝ) - 2) =
      epsilon ^ ((d : ℝ) - 1) := by
    calc
      _ = epsilon ^ (1 + ((d : ℝ) - 2)) := by
        rw [Real.rpow_add he, Real.rpow_one]
      _ = _ := congrArg (fun exponent : ℝ => epsilon ^ exponent) (by ring)
  have weight (R : ℝ) (hR : 0 < R) :
      epsilon * (epsilon * R) ^ ((d : ℝ) - 2) =
        epsilon ^ ((d : ℝ) - 1) * R ^ ((d : ℝ) - 2) := by
    rw [Real.mul_rpow he.le hR.le, ← mul_assoc, epsilonPower]
  symm
  calc
    _ = ∫⁻ R : ℝ in Ioi 1,
        ENNReal.ofReal (|epsilon|) *
          (ENNReal.ofReal ((epsilon * R) ^ ((d : ℝ) - 2)) * P (epsilon * R)) :=
      substitution
    _ = ∫⁻ R : ℝ in Ioi 1,
        ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) *
          (ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * P (epsilon * R)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro R hR
      dsimp only
      rw [abs_of_pos he, ← mul_assoc, ← ENNReal.ofReal_mul he.le,
        weight R (zero_lt_one.trans hR),
        ENNReal.ofReal_mul (Real.rpow_nonneg he.le _), mul_assoc]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.HardSphere.PositiveRadiusHomogeneousScaling
