module

public import Boltzmann.Estimates.Section6RegularDoubleSum
public import Boltzmann.Estimates.Section6ErrorDoubleSum

/-!
# A common epsilon threshold for all original positive layer widths

The consumer is `BlueprintProposition62FromClassRates.lean`. Both scalar
double sums are reused at the fixed upper width `tauMax`. Regular terms
decrease with the width. For the exceptional sum, the original support
`Lambda <= m + 1` and the original natural caps give `Lambda >= 10` at one
uniform epsilon threshold. Hence `m / 9 >= Lambda / 10`, so scaling from
`tauMax` preserves the requested rate at the actual width.

The threshold is chosen before the actual width, roots and profile set.
No class-integral rate, physical source or actual Proposition 6.2 estimate
is proved by this scalar adapter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintUniformClassRateSums
open Classical Boltzmann.Molecule
open scoped ENNReal BigOperators
noncomputable section

/-- Reuse the accepted regular double sum at the largest width. The same
epsilon threshold works for every smaller positive width and every finite
set of distinct actual profiles. The root argument remains its cardinality,
not the logarithmic exponent used by class counting. -/
theorem exists_pos_uniform_regular_double_sum_le
    (d : ℕ) (atomConstant tauMax logPower C13 C14 : ℝ)
    (atomNonnegative : 0 ≤ atomConstant) (tauMaxPositive : 0 < tauMax)
    (atomSmall : atomConstant * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (c14Positive : 0 < C14) (hierarchy : 1 / C14 < 1 / (5 * C13)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ epsilon0 → ∀ tau : ℝ,
      0 < tau → tau ≤ tauMax → ∀ (h : ℕ) (profiles : Finset (ℕ × ℕ)),
      (∀ index ∈ profiles, h ≤ index.2) →
      (∑ index ∈ profiles,
        ENNReal.ofReal (epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
          (|Real.log epsilon| ^ logPower * epsilon ^ (1 / (5 * C13))) ^ index.2)) ≤
        ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d / 3 + (h : ℝ) / C14)) := by
  obtain ⟨epsilon0, positive0, atMax⟩ :=
    Section6RegularDoubleSum.exists_pos_regular_double_sum_le d atomConstant tauMax logPower
      C13 C14 atomNonnegative tauMaxPositive atomSmall c14Positive hierarchy
  refine ⟨epsilon0, positive0, ?_⟩
  intro epsilon positive small tau tauPositive tauBound h profiles roots
  have atomBound : atomConstant * tau ^ (1 / 9 : ℝ) ≤
      atomConstant * tauMax ^ (1 / 9 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow tauPositive.le tauBound (by norm_num)) atomNonnegative
  calc
    _ ≤ ∑ index ∈ profiles,
        ENNReal.ofReal (epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
          (|Real.log epsilon| ^ logPower * epsilon ^ (1 / (5 * C13))) ^ index.2) := by
      apply Finset.sum_le_sum
      intro index _member
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg positive.le _)
      exact pow_le_pow_left₀
        (mul_nonneg atomNonnegative (Real.rpow_nonneg tauPositive.le _)) atomBound _
    _ ≤ _ := atMax epsilon positive small h profiles roots

private theorem clusterCap_ten_le_of_epsilon_small
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : parameters.epsilon ≤ Real.exp (-2))
    (ell : PositiveCumulantLayerIndex parameters.L) :
    10 ≤ parameters.Lambda ell.1 := by
  have logBound := Real.log_le_log parameters.epsilon_positive small
  rw [Real.log_exp] at logBound
  have logNegative := Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one
  have logLarge : (2 : ℝ) ≤ |Real.log parameters.epsilon| := by
    rw [abs_of_neg logNegative]
    linarith
  have terminalTwo : 2 ≤ parameters.A parameters.L :=
    (parameters.A_terminal_spec 2).mpr logLarge
  have layerTwo : 2 ≤ parameters.A ell.1 :=
    terminalTwo.trans (parameters.terminal_le_A dimension (Finset.mem_Icc.mp ell.2).2)
  have exponent : 4 ≤ 10 * parameters.scaleDimension := by omega
  rw [parameters.Lambda_eq ell.1 (Finset.mem_Icc.mp ell.2).2]
  calc
    10 ≤ (2 : ℕ) ^ 4 := by norm_num
    _ ≤ (2 : ℕ) ^ (10 * parameters.scaleDimension) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) exponent
    _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) :=
      Nat.pow_le_pow_left layerTwo _

private theorem atom_factor_scale
    (atomConstant tau tauMax ratio : ℝ) (tauMaxPositive : 0 < tauMax)
    (ratioPositive : 0 < ratio) (width : tauMax * ratio = tau) (m : ℕ) :
    (atomConstant * tau ^ (1 / 9 : ℝ)) ^ m =
      (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ m * ratio ^ ((m : ℝ) / 9) := by
  calc
    _ = ((atomConstant * tauMax ^ (1 / 9 : ℝ)) * ratio ^ (1 / 9 : ℝ)) ^ m := by
      rw [← width, Real.mul_rpow tauMaxPositive.le ratioPositive.le]
      congr 1
      ring
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast ratioPositive.le]
      congr 2
      ring

/-- Reuse the accepted exceptional double sum at `tauMax`, scaling every
actual profile by at least the exact target exponent. The original natural
caps supply `Lambda >= 10` internally at `epsilon <= exp(-2)`; the exceptional
support remains `Lambda <= m + 1`. No width-dependent threshold is selected.
-/
theorem exists_pos_uniform_error_double_sum_le
    (d : ℕ) (atomConstant tauMax logPower D C13 : ℝ)
    (atomNonnegative : 0 ≤ atomConstant) (tauMaxPositive : 0 < tauMax)
    (tauMaxSmall : tauMax < 1) (c13Positive : 0 < C13)
    (atomSmall : atomConstant * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ parameters : Proposition325Parameters,
      1 ≤ parameters.scaleDimension → parameters.epsilon ≤ epsilon0 →
      ∀ tau : ℝ, 0 < tau → tau ≤ tauMax →
      ∀ (ell : PositiveCumulantLayerIndex parameters.L) (h : ℕ)
        (profiles : Finset (ℕ × ℕ)),
      h ≤ parameters.A ell.1 →
      (∀ index ∈ profiles, parameters.Lambda ell.1 ≤ index.1 + 1) →
      (∑ index ∈ profiles,
        ENNReal.ofReal (parameters.epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
          (|Real.log parameters.epsilon| ^ logPower *
            parameters.epsilon ^ (1 / (5 * C13))) ^ index.2 *
          parameters.epsilon ^ (-D * (h : ℝ)))) ≤
        ENNReal.ofReal (tau ^ ((parameters.Lambda ell.1 : ℝ) / 10)) := by
  obtain ⟨epsilonMax, positiveMax, atMax⟩ :=
    Section6ErrorDoubleSum.exists_pos_error_double_sum_le d atomConstant tauMax logPower D C13
      atomNonnegative tauMaxPositive tauMaxSmall c13Positive atomSmall
  refine ⟨min epsilonMax (Real.exp (-2)), lt_min positiveMax (Real.exp_pos _), ?_⟩
  intro parameters dimension small tau tauPositive tauBound ell h profiles rootCap supported
  have smallMax : parameters.epsilon ≤ epsilonMax := small.trans (min_le_left _ _)
  have ten := clusterCap_ten_le_of_epsilon_small parameters dimension
    (small.trans (min_le_right _ _)) ell
  let ratio := tau / tauMax
  let targetExponent := (parameters.Lambda ell.1 : ℝ) / 10
  let base := parameters.epsilon ^ (2 * initialLinkUpsilon d / 5)
  let logFactor := |Real.log parameters.epsilon| ^ logPower *
    parameters.epsilon ^ (1 / (5 * C13))
  let loss := parameters.epsilon ^ (-D * (h : ℝ))
  have ratioPositive : 0 < ratio := div_pos tauPositive tauMaxPositive
  have ratioSmall : ratio ≤ 1 := (div_le_one tauMaxPositive).mpr tauBound
  have width : tauMax * ratio = tau := by
    dsimp only [ratio]
    field_simp [tauMaxPositive.ne']
  have baseNonnegative : 0 ≤ base := Real.rpow_nonneg parameters.epsilon_positive.le _
  have logNonnegative : 0 ≤ logFactor :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg parameters.epsilon_positive.le _)
  have lossNonnegative : 0 ≤ loss := Real.rpow_nonneg parameters.epsilon_positive.le _
  have each (index : ℕ × ℕ) (member : index ∈ profiles) :
      ENNReal.ofReal (base * (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
        logFactor ^ index.2 * loss) ≤
      ENNReal.ofReal (ratio ^ targetExponent) *
        ENNReal.ofReal (base * (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
          logFactor ^ index.2 * loss) := by
    have atomLower : (parameters.Lambda ell.1 : ℝ) ≤ (index.1 : ℝ) + 1 := by
      exact_mod_cast supported index member
    have tenReal : (10 : ℝ) ≤ (parameters.Lambda ell.1 : ℝ) := by exact_mod_cast ten
    have exponent : targetExponent ≤ (index.1 : ℝ) / 9 := by
      dsimp only [targetExponent]
      linarith
    have ratioBound : ratio ^ ((index.1 : ℝ) / 9) ≤ ratio ^ targetExponent :=
      Real.rpow_le_rpow_of_exponent_ge ratioPositive ratioSmall exponent
    have maxNonnegative : 0 ≤ base *
        (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 * logFactor ^ index.2 * loss :=
      mul_nonneg (mul_nonneg (mul_nonneg baseNonnegative
        (pow_nonneg (mul_nonneg atomNonnegative (Real.rpow_nonneg tauMaxPositive.le _)) _))
        (pow_nonneg logNonnegative _)) lossNonnegative
    have realBound : base * (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
        logFactor ^ index.2 * loss ≤
        ratio ^ targetExponent * (base * (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
          logFactor ^ index.2 * loss) := calc
      _ = ratio ^ ((index.1 : ℝ) / 9) *
          (base * (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
            logFactor ^ index.2 * loss) := by
        rw [atom_factor_scale atomConstant tau tauMax ratio tauMaxPositive ratioPositive width]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ratioBound maxNonnegative
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg ratioPositive.le targetExponent)] using
      ENNReal.ofReal_le_ofReal realBound
  change (∑ index ∈ profiles,
    ENNReal.ofReal (base * (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
      logFactor ^ index.2 * loss)) ≤ _
  calc
    _ ≤ ∑ index ∈ profiles,
        ENNReal.ofReal (ratio ^ targetExponent) *
          ENNReal.ofReal (base * (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
            logFactor ^ index.2 * loss) := Finset.sum_le_sum each
    _ = ENNReal.ofReal (ratio ^ targetExponent) *
        ∑ index ∈ profiles,
          ENNReal.ofReal (base * (atomConstant * tauMax ^ (1 / 9 : ℝ)) ^ index.1 *
            logFactor ^ index.2 * loss) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (ratio ^ targetExponent) *
        ENNReal.ofReal (tauMax ^ targetExponent) :=
      mul_le_mul_right (atMax parameters dimension smallMax ell h profiles rootCap supported) _
    _ = ENNReal.ofReal (tau ^ targetExponent) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ratioPositive.le targetExponent),
        ← Real.mul_rpow ratioPositive.le tauMaxPositive.le, mul_comm ratio tauMax, width]

end
end Boltzmann.Estimates.BlueprintUniformClassRateSums
