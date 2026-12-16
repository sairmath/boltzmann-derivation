module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The scalar sum of the original regular molecular rates

Printed page 85, equations (9.52)--(9.53), leave a sum over distinct
atom-count/rho profiles after the actual class multiplicities are counted.
This module sums precisely the resulting two geometric factors, retaining
the atom-free term and the original C13/C14 exponents. Its threshold is
uniform in the finite profile set and in the number of roots.

The constant and logarithmic power are the combined counting and analytic
coefficients. No whole-Q rate, source qualification, Bol bound, or actual
Proposition 6.2 estimate is assumed or produced by this scalar theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6RegularDoubleSum
open Classical Boltzmann.Molecule
open scoped ENNReal BigOperators
noncomputable section

private theorem finite_half_double_sum_le_four (profiles : Finset (ℕ × ℕ)) :
    (∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) ≤ 4 := by
  have first := summable_geometric_two.sum_le_tsum (profiles.image Prod.fst)
    (fun _ _ => by positivity)
  have second := summable_geometric_two.sum_le_tsum (profiles.image Prod.snd)
    (fun _ _ => by positivity)
  rw [tsum_geometric_two] at first second
  calc
    _ ≤ ∑ index ∈ (profiles.image Prod.fst) ×ˢ (profiles.image Prod.snd),
        (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro index member
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨index, member, rfl⟩,
            Finset.mem_image.mpr ⟨index, member, rfl⟩⟩
      · intro _ _ _
        positivity
    _ = (∑ m ∈ profiles.image Prod.fst, (1 / 2 : ℝ) ^ m) *
        (∑ rho ∈ profiles.image Prod.snd, (1 / 2 : ℝ) ^ rho) := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ ≤ 2 * 2 := mul_le_mul first second (by positivity) (by norm_num)
    _ = 4 := by norm_num

/-- Sum the original regular (9.52)--(9.53) scalar rates. The supplied
finite set contains distinct profiles; its source multiplicities must
already have been included in `atomConstant` and `logPower`. The original
hierarchy gap, rather than an altered rho budget, absorbs the logarithm. -/
theorem exists_pos_regular_double_sum_le
    (d : ℕ) (atomConstant tau logPower C13 C14 : ℝ)
    (atomNonnegative : 0 ≤ atomConstant) (tauPositive : 0 < tau)
    (atomSmall : atomConstant * tau ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (c14Positive : 0 < C14) (hierarchy : 1 / C14 < 1 / (5 * C13)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ epsilon0 → ∀ (h : ℕ) (profiles : Finset (ℕ × ℕ)),
      (∀ index ∈ profiles, h ≤ index.2) →
      (∑ index ∈ profiles,
        ENNReal.ofReal (epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (atomConstant * tau ^ (1 / 9 : ℝ)) ^ index.1 *
          (|Real.log epsilon| ^ logPower * epsilon ^ (1 / (5 * C13))) ^ index.2)) ≤
        ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d / 3 + (h : ℝ) / C14)) := by
  obtain ⟨logThreshold, logPositive, logBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 2) ENNReal.ofReal_ne_top logPower (1 / (5 * C13))
      (1 / C14) hierarchy
  obtain ⟨powerThreshold, powerPositive, powerBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 4) ENNReal.ofReal_ne_top 0 (2 * initialLinkUpsilon d / 5)
      (initialLinkUpsilon d / 3) (by have := initialLinkUpsilon_pos d; linarith)
  refine ⟨min 1 (min logThreshold powerThreshold),
    lt_min (by norm_num) (lt_min logPositive powerPositive), ?_⟩
  intro epsilon positive small h profiles roots
  have epsilonSmall : epsilon ≤ 1 := small.trans (min_le_left _ _)
  have logSmall : epsilon ≤ logThreshold :=
    small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have powerSmall : epsilon ≤ powerThreshold :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have logReal : 2 * |Real.log epsilon| ^ logPower * epsilon ^ (1 / (5 * C13)) ≤
      epsilon ^ (1 / C14) := by
    have bound := logBound epsilon positive logSmall
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  have powerReal : 4 * epsilon ^ (2 * initialLinkUpsilon d / 5) ≤
      epsilon ^ (initialLinkUpsilon d / 3) := by
    have bound := powerBound epsilon positive powerSmall
    simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one] at bound
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  let a := atomConstant * tau ^ (1 / 9 : ℝ)
  let b := |Real.log epsilon| ^ logPower * epsilon ^ (1 / (5 * C13))
  let base := epsilon ^ (2 * initialLinkUpsilon d / 5)
  let rootPower := epsilon ^ ((h : ℝ) / C14)
  have aNonnegative : 0 ≤ a :=
    mul_nonneg atomNonnegative (Real.rpow_nonneg tauPositive.le _)
  have bNonnegative : 0 ≤ b := by dsimp [b]; positivity
  have bSmall : b ≤ (1 / 2 : ℝ) * epsilon ^ (1 / C14) := by
    dsimp [b]
    linarith
  have each (index : ℕ × ℕ) (member : index ∈ profiles) :
      base * a ^ index.1 * b ^ index.2 ≤
        base * rootPower * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) := by
    have rhoPower : b ^ index.2 ≤ (1 / 2 : ℝ) ^ index.2 * rootPower := calc
      _ ≤ ((1 / 2 : ℝ) * epsilon ^ (1 / C14)) ^ index.2 :=
        pow_le_pow_left₀ bNonnegative bSmall _
      _ = (1 / 2 : ℝ) ^ index.2 * epsilon ^ ((index.2 : ℝ) / C14) := by
        rw [mul_pow, ← Real.rpow_mul_natCast positive.le]
        congr 2
        ring
      _ ≤ (1 / 2 : ℝ) ^ index.2 * rootPower := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge positive epsilonSmall
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (roots index member))
          c14Positive.le
    calc
      _ ≤ base * (1 / 2 : ℝ) ^ index.1 *
          ((1 / 2 : ℝ) ^ index.2 * rootPower) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aNonnegative atomSmall _)
            (Real.rpow_nonneg positive.le _)
        · exact rhoPower
        · exact pow_nonneg bNonnegative _
        · dsimp [base]
          positivity
      _ = _ := by ring
  have realSum : (∑ index ∈ profiles, base * a ^ index.1 * b ^ index.2) ≤
      epsilon ^ (initialLinkUpsilon d / 3 + (h : ℝ) / C14) := calc
    _ ≤ ∑ index ∈ profiles,
        base * rootPower * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) :=
      Finset.sum_le_sum each
    _ = base * rootPower *
        (∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ base * rootPower * 4 :=
      mul_le_mul_of_nonneg_left (finite_half_double_sum_le_four profiles) (by
        dsimp [base, rootPower]
        positivity)
    _ = (4 * base) * rootPower := by ring
    _ ≤ epsilon ^ (initialLinkUpsilon d / 3) * rootPower :=
      mul_le_mul_of_nonneg_right powerReal (Real.rpow_nonneg positive.le _)
    _ = _ := (Real.rpow_add positive _ _).symm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun index _ => by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg positive.le _)
      (pow_nonneg aNonnegative _)) (pow_nonneg bNonnegative _))]
  exact ENNReal.ofReal_le_ofReal realSum

end
end Boltzmann.Estimates.Section6RegularDoubleSum
