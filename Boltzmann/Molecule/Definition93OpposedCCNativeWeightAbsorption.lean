module

public import Boltzmann.Molecule.Definition93OriginalCaseOneWeightAbsorption
public import Mathlib.Data.ENNReal.Inv

/-!
# The literal native opposed C/C weight in nonnegative integrals



Locked arXiv:2408.07818v3, P9.3(2) Case1, printed80, after (9.34).
This exact representation bridge applies the proved real scalar estimate
to the native lower-integral coefficient: natural radius power, inverse
ofReal absolute-time-gap power and both actual real velocity powers.
No rounded exponent or arbitrary supplied majorant replaces that weight.
The three lower bounds must subsequently be obtained from the SAME
original supported test; this lemma alone is not the integral gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCNativeWeightAbsorption

open scoped ENNReal

noncomputable section

/-- The exact native nonnegative coefficient obeys the printed epsilon
gain, with the inverse gap interpreted only under its positive lower bound. -/
theorem native_coefficient_le_power {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (timeF timeG : ℝ) (v1 v7 yF : Velocity d)
    (gapLower : epsilon ^ upsilon ≤ |timeG - timeF|)
    (firstLower : epsilon ^ upsilon ≤ ‖yF - v1‖)
    (lastLower : epsilon ^ upsilon ≤ ‖v7 - yF‖) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ((ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        (ENNReal.ofReal (‖yF - v1‖ ^ (-((d : ℝ) - 2))) *
          ENNReal.ofReal (‖v7 - yF‖ ^ (-((d : ℝ) - 2))))) ≤
      ENNReal.ofReal (epsilon ^ upsilon) := by
  have absorbed := OriginalCaseOneWeightAbsorption.weight_le_half_and_prefactor_le_power
    hd he heOne upsilon hupsilon timeF timeG v1 v7 yF gapLower lastLower
    (by simpa only [norm_sub_rev] using firstLower)
  have timePositive : 0 < |timeG - timeF| :=
    (Real.rpow_pos_of_pos he upsilon).trans_le gapLower
  have timePower : |timeG - timeF| ^ (-(d : ℝ)) = (|timeG - timeF| ^ d)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]
  have radiusPower : epsilon ^ ((d : ℝ) - 1) = epsilon ^ (d - 1) := by
    have exponent : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [← exponent, Real.rpow_natCast]
  have realBound : epsilon ^ (d - 1) *
      ((|timeG - timeF| ^ d)⁻¹ *
        (‖yF - v1‖ ^ (-((d : ℝ) - 2)) *
          ‖v7 - yF‖ ^ (-((d : ℝ) - 2)))) ≤ epsilon ^ upsilon := by
    simpa only [timePower, radiusPower, norm_sub_rev, mul_assoc, mul_comm, mul_left_comm]
      using absorbed.2
  have lifted := ENNReal.ofReal_le_ofReal realBound
  simpa only [ENNReal.ofReal_mul (pow_nonneg he.le _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (yF - v1)) _),
    ENNReal.ofReal_inv_of_pos (pow_pos timePositive d)] using lifted

end

end Boltzmann.Molecule.OpposedCCNativeWeightAbsorption
