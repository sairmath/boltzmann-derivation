module

public import Boltzmann.Molecule.Definition93OriginalWeightedTwoClockProfileLimit
public import Boltzmann.Molecule.Definition93OriginalCaseOneWeightAbsorption

/-!
# The original Case 1 weighted profile limit and its epsilon gain



Locked arXiv:2408.07818v3, Proposition 9.3(2), (9.23), (9.33)--(9.34),
printed pages 78--80. This consumer joins the proved literal weighted
profile limit to the paper's exact scalar epsilon absorption. The SAME
signed test, common profile scale, fixed endpoints and two clocks remain.
The support condition is imposed only where the original Q is nonzero;
no separation at the recovered phase or weighted majorant is assumed.

The result is the local scaled profile limit and its pointwise bound by
epsilon^upsilon times the SAME Q at the common phase. It does not yet
integrate over clocks or perpendicular velocities or identify the actual
opposed C/C source, and therefore is not the full bound (9.25).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalWeightedProfileLimitGain

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The original support separation, including its zero-test branch,
gives the paper's epsilon cap at every common phase. -/
theorem abs_scaled_original_weight_mul_le {d : ℕ} (dimension : 2 ≤ d)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (epsilonLeOne : epsilon ≤ 1)
    (upsilon : ℝ) (upsilonRange : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (z1 z7 : PhasePoint d)
    (gapLower : epsilon ^ upsilon ≤ |t2 - t1|)
    (Q : PhasePoint d → ℝ)
    (separated : ∀ p, Q p ≠ 0 →
      epsilon ^ upsilon ≤ ‖z7.2 - p.2‖ ∧ epsilon ^ upsilon ≤ ‖z1.2 - p.2‖)
    (p : PhasePoint d) :
    |epsilon ^ ((d : ℝ) - 1) * (|t2 - t1| ^ d)⁻¹ *
      OriginalWeightedTwoClockProfileLimit.printedWeight z1.2 z7.2 p * Q p| ≤
      epsilon ^ upsilon * |Q p| := by
  by_cases zero : Q p = 0
  · simp only [zero, mul_zero, abs_zero, le_refl]
  · obtain ⟨lastLower, firstLower⟩ := separated p zero
    have absorbed := OriginalCaseOneWeightAbsorption.weight_le_half_and_prefactor_le_power
      dimension positiveEpsilon epsilonLeOne upsilon upsilonRange t1 t2
      z1.2 z7.2 p.2 gapLower lastLower firstLower
    have timePower : |t2 - t1| ^ (-(d : ℝ)) = (|t2 - t1| ^ d)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]
    have coefficientBound : epsilon ^ ((d : ℝ) - 1) * (|t2 - t1| ^ d)⁻¹ *
        OriginalWeightedTwoClockProfileLimit.printedWeight z1.2 z7.2 p ≤
          epsilon ^ upsilon := by
      simpa only [timePower, OriginalWeightedTwoClockProfileLimit.printedWeight, mul_assoc]
        using absorbed.2
    have coefficientNonnegative : 0 ≤
        epsilon ^ ((d : ℝ) - 1) * (|t2 - t1| ^ d)⁻¹ *
          OriginalWeightedTwoClockProfileLimit.printedWeight z1.2 z7.2 p := by
      unfold OriginalWeightedTwoClockProfileLimit.printedWeight
      positivity
    rw [abs_mul, abs_of_nonneg coefficientNonnegative]
    exact mul_le_mul_of_nonneg_right coefficientBound (abs_nonneg (Q p))

/-- The local original profile limit retains epsilon^(d-1), and its actual
limit has the paper's epsilon^upsilon gain on the original support. -/
theorem tendsto_scaled_original_weighted_profiles_and_gain {d : ℕ}
    (dimension : 2 ≤ d)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (epsilonLeOne : epsilon ≤ 1)
    (upsilon : ℝ) (upsilonRange : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (z1 z7 : PhasePoint d)
    (gapLower : epsilon ^ upsilon ≤ |t2 - t1|)
    (Q : PhasePoint d → ℝ) (continuousQ : Continuous Q)
    (compactQ : HasCompactSupport Q)
    (separated : ∀ p, Q p ≠ 0 →
      epsilon ^ upsilon ≤ ‖z7.2 - p.2‖ ∧ epsilon ^ upsilon ≤ ‖z1.2 - p.2‖)
    (rho1 rho2 : Position d → ℝ)
    (nonnegative1 : ∀ x, 0 ≤ rho1 x) (nonnegative2 : ∀ x, 0 ≤ rho2 x)
    (compact1 : HasCompactSupport rho1) (compact2 : HasCompactSupport rho2)
    (mass1 : ∫ x, rho1 x = 1) (mass2 : ∫ x, rho2 x = 1) :
    let common := OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 0
    let result := epsilon ^ ((d : ℝ) - 1) * (|t2 - t1| ^ d)⁻¹ *
      OriginalWeightedTwoClockProfileLimit.printedWeight z1.2 z7.2 common * Q common
    Tendsto (fun scale : ℝ => epsilon ^ ((d : ℝ) - 1) *
      ∫ phase : PhasePoint d,
        (scale ^ d * rho1 (scale •
          (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).1)) *
        (scale ^ d * rho2 (scale •
          (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase).2)) *
        OriginalWeightedTwoClockProfileLimit.printedWeight z1.2 z7.2 phase * Q phase)
      atTop (𝓝 result) ∧ |result| ≤ epsilon ^ upsilon * |Q common| := by
  have radiusPositive : 0 < epsilon ^ upsilon :=
    Real.rpow_pos_of_pos positiveEpsilon upsilon
  have different : t1 ≠ t2 := by
    intro equal
    exact (ne_of_gt (radiusPositive.trans_le gapLower))
      (by simp only [equal, sub_self, abs_zero])
  have approximation :=
    OriginalWeightedTwoClockProfileLimit.integrable_and_tendsto_original_weighted_two_position_profiles
      dimension t1 t2 different z1 z7 (epsilon ^ upsilon) radiusPositive
      Q continuousQ compactQ separated rho1 rho2 nonnegative1 nonnegative2
      compact1 compact2 mass1 mass2
  constructor
  · simpa only [mul_assoc] using approximation.2.const_mul (epsilon ^ ((d : ℝ) - 1))
  · exact abs_scaled_original_weight_mul_le dimension positiveEpsilon epsilonLeOne
      upsilon upsilonRange t1 t2 z1 z7 gapLower Q separated
      (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 0)

end

end Boltzmann.Molecule.OriginalWeightedProfileLimitGain
