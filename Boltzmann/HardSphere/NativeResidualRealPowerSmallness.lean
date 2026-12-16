module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real-power smallness of the literal residual coefficient


Locked arXiv:2408.07818v3, Proposition 9.3(2), (9.23) and
Case 3, printed pages 78 and 81--82, (9.42)--(9.45). The actual
native-unit frame coefficient has one reciprocal clock gap and two
reciprocal speed terms. The three original epsilon^upsilon lower
bounds give exactly 32 * epsilon^(1 - 2*upsilon).

The first estimate holds for every positive epsilon and every real
upsilon. When upsilon < 1/2, an explicit positive epsilon threshold
depending only on upsilon and the requested positive tolerance is
chosen before all clock gaps and speeds. No real exponent is rounded,
and no spatial dimension, derivative bound, injectivity or source law
is supplied or asserted. The clock gap retains its original sign inside
the quotient and its absolute value in the separation assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeResidualRealPowerSmallness

noncomputable section

/-- The literal clock-and-two-speed coefficient is bounded by its exact
real epsilon power, without a small-epsilon or upsilon-range premise. -/
theorem clock_speed_coefficient_le_power
    {epsilon : ℝ} (he : 0 < epsilon) (upsilon Delta a b : ℝ)
    (gapLower : epsilon ^ upsilon ≤ |Delta|)
    (firstLower : epsilon ^ upsilon ≤ a)
    (secondLower : epsilon ^ upsilon ≤ b) :
    |epsilon / Delta| * (16 / a + 16 / b) ≤
      32 * epsilon ^ (1 - 2 * upsilon) := by
  have radiusPositive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have firstPositive : 0 < a := radiusPositive.trans_le firstLower
  have secondPositive : 0 < b := radiusPositive.trans_le secondLower
  have quotientBound : |epsilon / Delta| ≤ epsilon / epsilon ^ upsilon := by
    rw [abs_div, abs_of_pos he]
    exact div_le_div_of_nonneg_left he.le radiusPositive gapLower
  have firstBound : 16 / a ≤ 16 / epsilon ^ upsilon :=
    div_le_div_of_nonneg_left (by norm_num) radiusPositive firstLower
  have secondBound : 16 / b ≤ 16 / epsilon ^ upsilon :=
    div_le_div_of_nonneg_left (by norm_num) radiusPositive secondLower
  have sumBound : 16 / a + 16 / b ≤ 32 / epsilon ^ upsilon := by
    calc
      16 / a + 16 / b ≤ 16 / epsilon ^ upsilon + 16 / epsilon ^ upsilon :=
        add_le_add firstBound secondBound
      _ = 32 / epsilon ^ upsilon := by ring
  have powers :
      (epsilon / epsilon ^ upsilon) * (32 / epsilon ^ upsilon) =
        32 * epsilon ^ (1 - 2 * upsilon) := by
    rw [show 1 - 2 * upsilon = (1 - upsilon) - upsilon by ring,
      Real.rpow_sub he, Real.rpow_sub he, Real.rpow_one]
    ring
  exact (mul_le_mul quotientBound sumBound
    (add_nonneg (div_nonneg (by norm_num) firstPositive.le)
      (div_nonneg (by norm_num) secondPositive.le))
    (div_nonneg he.le radiusPositive.le)).trans_eq powers

/-- A positive threshold fixed before all geometry makes the literal
coefficient at most any prescribed positive tolerance. One valid choice
is min 1 ((delta/32)^((1-2*upsilon)⁻¹)); all powers remain real. -/
theorem exists_positive_threshold_clock_speed_coefficient_le
    (upsilon : ℝ) (hupsilon : upsilon < 1 / 2)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ (Delta a b : ℝ),
          epsilon ^ upsilon ≤ |Delta| → epsilon ^ upsilon ≤ a →
          epsilon ^ upsilon ≤ b →
          |epsilon / Delta| * (16 / a + 16 / b) ≤ delta := by
  have exponentPositive : 0 < 1 - 2 * upsilon := by linarith
  have basePositive : 0 < delta / 32 := div_pos hdelta (by norm_num)
  let cutoff : ℝ := (delta / 32) ^ ((1 - 2 * upsilon)⁻¹)
  have cutoffPositive : 0 < cutoff :=
    Real.rpow_pos_of_pos basePositive _
  refine ⟨min 1 cutoff, lt_min zero_lt_one cutoffPositive, min_le_left _ _, ?_⟩
  intro epsilon he hsmall Delta a b gapLower firstLower secondLower
  have powerBound : epsilon ^ (1 - 2 * upsilon) ≤ delta / 32 := by
    calc
      epsilon ^ (1 - 2 * upsilon) ≤ cutoff ^ (1 - 2 * upsilon) :=
        Real.rpow_le_rpow he.le (hsmall.trans (min_le_right _ _)) exponentPositive.le
      _ = delta / 32 := by
        dsimp only [cutoff]
        rw [← Real.rpow_mul basePositive.le,
          inv_mul_cancel₀ exponentPositive.ne', Real.rpow_one]
  calc
    |epsilon / Delta| * (16 / a + 16 / b) ≤
        32 * epsilon ^ (1 - 2 * upsilon) :=
      clock_speed_coefficient_le_power he upsilon Delta a b gapLower firstLower secondLower
    _ ≤ 32 * (delta / 32) := mul_le_mul_of_nonneg_left powerBound (by norm_num)
    _ = delta := by ring

end

end Boltzmann.HardSphere.NativeResidualRealPowerSmallness
