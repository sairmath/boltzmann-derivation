module

public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Data.ENNReal.Inv

/-!
# Literal Case 3 weight absorption at the original paper exponent


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and Case 3, (9.45). The exponent is the existing original
RawIncidence.upsilon d, not a freely supplied exponent. Its reciprocal
power formula implies the paper range internally. The three original
lower bounds control the actual clock power -d and the two inverse
relative-speed factors, including d = 2.

The resulting loss is at most epsilon^(-1/2), and the original natural
epsilon^(d-1) prefactor gives epsilon^upsilon for 0 < epsilon <= 1.
The native ENNReal coefficient is connected to this real estimate with
its exact inverse gap and both inverse-speed factors. No exponent is
rounded, and no arbitrary weight or error bound is supplied. This is a
scalar statement, not a source, integral or physical fixed-fiber law.
The separate residual-Jacobian factor 2 is not absorbed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCNativeWeight

open scoped ENNReal

noncomputable section

theorem paper_upsilon_range {d : ℕ} (hd : 1 ≤ d) :
    0 < RawIncidence.upsilon d ∧
      RawIncidence.upsilon d < 1 / (6 * (d : ℝ)) := by
  have naturalLower : ∀ n : ℕ, 1 ≤ n → 6 * n < 3 ^ (n + 1) := by
    intro n lower
    induction n, lower using Nat.le_induction with
    | base => norm_num
    | succ n lower ih =>
      rw [pow_succ]
      omega
  have powerLower : 6 * (d : ℝ) < (3 : ℝ) ^ (d + 1) := by
    exact_mod_cast naturalLower d hd
  have dimension : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  refine ⟨RawIncidence.upsilon_pos d, ?_⟩
  rw [RawIncidence.upsilon_eq]
  simpa only [one_div] using
    one_div_lt_one_div_of_lt denominatorPositive powerLower

/-- At the actual original exponent, the literal Case 3 weight has at
most a half-power loss and its original natural prefactor absorbs it.
No separate exponent-range hypothesis or small-scale threshold is needed. -/
theorem weight_le_half_and_prefactor_le_power {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (timeF timeG : ℝ) (initial terminal : PhasePoint d) (shared : Velocity d)
    (gapLower : epsilon ^ RawIncidence.upsilon d ≤ |timeG - timeF|)
    (firstLower : epsilon ^ RawIncidence.upsilon d ≤ ‖shared - initial.2‖)
    (lastLower : epsilon ^ RawIncidence.upsilon d ≤ ‖terminal.2 - shared‖) :
    let W := |timeG - timeF| ^ (-(d : ℝ)) *
      ‖shared - initial.2‖⁻¹ * ‖terminal.2 - shared‖⁻¹
    W ≤ epsilon ^ (-(1 / 2 : ℝ)) ∧
      epsilon ^ (d - 1) * W ≤ epsilon ^ RawIncidence.upsilon d := by
  let upsilon := RawIncidence.upsilon d
  let W := |timeG - timeF| ^ (-(d : ℝ)) *
    ‖shared - initial.2‖⁻¹ * ‖terminal.2 - shared‖⁻¹
  change W ≤ epsilon ^ (-(1 / 2 : ℝ)) ∧
    epsilon ^ (d - 1) * W ≤ epsilon ^ upsilon
  have hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) :=
    paper_upsilon_range (by omega)
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have dimensionScaled : 2 * upsilon ≤ (d : ℝ) * upsilon :=
    mul_le_mul_of_nonneg_right dimension hupsilon.1.le
  have radiusPositive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have gapBound : |timeG - timeF| ^ (-(d : ℝ)) ≤
      (epsilon ^ upsilon) ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive gapLower (by linarith)
  have firstBound : ‖shared - initial.2‖⁻¹ ≤
      (epsilon ^ upsilon) ^ (-1 : ℝ) := by
    simpa only [Real.rpow_neg_one] using
      (Real.rpow_le_rpow_of_nonpos radiusPositive firstLower
        (by norm_num : (-1 : ℝ) ≤ 0))
  have lastBound : ‖terminal.2 - shared‖⁻¹ ≤
      (epsilon ^ upsilon) ^ (-1 : ℝ) := by
    simpa only [Real.rpow_neg_one] using
      (Real.rpow_le_rpow_of_nonpos radiusPositive lastLower
        (by norm_num : (-1 : ℝ) ≤ 0))
  have pairBound := mul_le_mul gapBound firstBound
    (inv_nonneg.mpr (norm_nonneg (shared - initial.2)))
    (Real.rpow_nonneg radiusPositive.le (-(d : ℝ)))
  have productBound : W ≤
      (epsilon ^ upsilon) ^ (-(d : ℝ)) *
        (epsilon ^ upsilon) ^ (-1 : ℝ) * (epsilon ^ upsilon) ^ (-1 : ℝ) :=
    mul_le_mul pairBound lastBound
      (inv_nonneg.mpr (norm_nonneg (terminal.2 - shared)))
      (mul_nonneg (Real.rpow_nonneg radiusPositive.le (-(d : ℝ)))
        (Real.rpow_nonneg radiusPositive.le (-1 : ℝ)))
  have combined :
      (epsilon ^ upsilon) ^ (-(d : ℝ)) *
        (epsilon ^ upsilon) ^ (-1 : ℝ) * (epsilon ^ upsilon) ^ (-1 : ℝ) =
      epsilon ^ (upsilon * (-(d : ℝ)) + upsilon * (-1) + upsilon * (-1)) := by
    simp only [← Real.rpow_mul he.le, ← Real.rpow_add he]
  have lossExponent : -(1 / 2 : ℝ) ≤
      upsilon * (-(d : ℝ)) + upsilon * (-1) + upsilon * (-1) := by
    nlinarith
  have halfBound : W ≤ epsilon ^ (-(1 / 2 : ℝ)) :=
    (productBound.trans_eq combined).trans
      (Real.rpow_le_rpow_of_exponent_ge he heOne lossExponent)
  have upsilonSmall : upsilon < (1 / 2 : ℝ) := by nlinarith
  have radiusPower : epsilon ^ ((d : ℝ) - 1) = epsilon ^ (d - 1) := by
    have exponent : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [← exponent, Real.rpow_natCast]
  refine ⟨halfBound, ?_⟩
  rw [← radiusPower]
  calc
    epsilon ^ ((d : ℝ) - 1) * W ≤
        epsilon ^ ((d : ℝ) - 1) * epsilon ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left halfBound (Real.rpow_nonneg he.le _)
    _ = epsilon ^ (((d : ℝ) - 1) + (-(1 / 2 : ℝ))) :=
      (Real.rpow_add he _ _).symm
    _ ≤ epsilon ^ upsilon :=
      Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)

/-- The literal native nonnegative coefficient, with the natural clock
power and the two actual inverse-speed factors, has coefficient-one gain
at the original paper exponent. The residual-Jacobian factor is separate. -/
theorem native_coefficient_le_power {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (timeF timeG : ℝ) (initial terminal : PhasePoint d) (shared : Velocity d)
    (gapLower : epsilon ^ RawIncidence.upsilon d ≤ |timeG - timeF|)
    (firstLower : epsilon ^ RawIncidence.upsilon d ≤ ‖shared - initial.2‖)
    (lastLower : epsilon ^ RawIncidence.upsilon d ≤ ‖terminal.2 - shared‖) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ((ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        (ENNReal.ofReal (‖shared - initial.2‖⁻¹) *
          ENNReal.ofReal (‖terminal.2 - shared‖⁻¹))) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) := by
  have absorbed := weight_le_half_and_prefactor_le_power hd he heOne
    timeF timeG initial terminal shared gapLower firstLower lastLower
  have timePositive : 0 < |timeG - timeF| :=
    (Real.rpow_pos_of_pos he (RawIncidence.upsilon d)).trans_le gapLower
  have timePower : |timeG - timeF| ^ (-(d : ℝ)) = (|timeG - timeF| ^ d)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]
  have realBound : epsilon ^ (d - 1) *
      ((|timeG - timeF| ^ d)⁻¹ *
        (‖shared - initial.2‖⁻¹ * ‖terminal.2 - shared‖⁻¹)) ≤
      epsilon ^ RawIncidence.upsilon d := by
    simpa only [timePower, mul_assoc] using absorbed.2
  have lifted := ENNReal.ofReal_le_ofReal realBound
  simpa only [ENNReal.ofReal_mul (pow_nonneg he.le _),
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)),
    ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg (shared - initial.2))),
    ENNReal.ofReal_inv_of_pos (pow_pos timePositive d)] using lifted

end

end Boltzmann.Molecule.OriginalNonserialCCNativeWeight
