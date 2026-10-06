module

public import Boltzmann.Molecule.Definition93OriginalCaseTwoNativeWeightGain
public import Mathlib.Data.ENNReal.Inv

/-!
# The exact original cross-bottom native coefficient


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
the scalar absorption after (9.40). The proved real native-height bound
is transported to the literal nonnegative coefficient in the actual
boundary density: the natural radius power, inverse absolute-clock-gap
power, inverse residual norm, exact native height factor and first real
velocity power. Its multiplication order agrees with the density profile.

The threshold epsilon <= 1/64 precedes upsilon and all geometric data.
The actual dimension-two height exponent is retained. The gap bounds
remain explicit here and must later come from the SAME original test's
support. No source, profile, finite-mass or transformed-support law is
assumed, and this scalar bridge does not itself assert an integral gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomNativeCoefficient

open scoped ENNReal

noncomputable section

/-- The literal native Case 2 coefficient has the original epsilon gain;
the inverse clock factor is converted only under its positive lower bound. -/
theorem native_coefficient_le_power {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (timeF timeG : ℝ) (v1 shared : Velocity d) (zeta : Position d)
    (gapLower : epsilon ^ upsilon ≤ |timeF - timeG|)
    (firstLower : epsilon ^ upsilon ≤ ‖shared - v1‖)
    (zetaLower : (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ((ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ((ENNReal.ofReal (‖zeta‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2))) *
          ENNReal.ofReal (‖shared - v1‖ ^ (-((d : ℝ) - 2))))) ≤
      ENNReal.ofReal (epsilon ^ upsilon) := by
  have absorbed :=
    OriginalCaseTwoNativeWeightGain.native_weight_le_two_thirds_and_prefactor_le_power
      hd he hsmall upsilon hupsilon timeF timeG v1 shared zeta gapLower
      (by simpa only [norm_sub_rev] using firstLower) zetaLower
  have timePositive : 0 < |timeF - timeG| :=
    (Real.rpow_pos_of_pos he upsilon).trans_le gapLower
  have exponent : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have timePower : |timeF - timeG| ^ (-((d : ℝ) - 1)) =
      (|timeF - timeG| ^ (d - 1))⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _) _, ← exponent, Real.rpow_natCast]
  have radiusPower : epsilon ^ ((d : ℝ) - 1) = epsilon ^ (d - 1) := by
    rw [← exponent, Real.rpow_natCast]
  have realBound : epsilon ^ (d - 1) *
      ((|timeF - timeG| ^ (d - 1))⁻¹ *
        ((‖zeta‖⁻¹ *
          (1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
          ‖shared - v1‖ ^ (-((d : ℝ) - 2)))) ≤ epsilon ^ upsilon := by
    simpa only [timePower, radiusPower, Real.rpow_neg_one, norm_sub_rev,
      mul_assoc, mul_comm, mul_left_comm] using absorbed.2
  have lifted := ENNReal.ofReal_le_ofReal realBound
  simpa only [ENNReal.ofReal_mul (pow_nonneg he.le _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)),
    ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg (shared - v1)) _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg zeta)),
    ENNReal.ofReal_inv_of_pos (pow_pos timePositive (d - 1))] using lifted

end

end Boltzmann.Molecule.OriginalCrossBottomNativeCoefficient
