module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.Section6ErrorTailAbsorption
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The scalar sum of the original exceptional molecular rates

The actual exceptional profiles satisfy `Lambda <= m + 1`. This module
retains that exact threshold, sums distinct profiles with two half-geometric
factors, and consumes the original natural-cap tail absorption. The original
epsilon prefactor and the exceptional root loss occur exactly once.

This is a scalar consumer of the original rate expression. It assumes no
whole-Q estimate, supplies no such estimate, and does not assert Proposition
6.2. Actual source multiplicities belong in the combined atom constant and
logarithmic power before this finite profile sum is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ErrorDoubleSum
open Classical Boltzmann.Molecule
open Section6ErrorTailAbsorption
open scoped ENNReal BigOperators
noncomputable section

private theorem finite_half_double_sum_le_four (profiles : Finset (ℕ × ℕ)) :
    (∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) ≤ 4 := by
  have summable := summable_geometric_two.mul_of_nonneg summable_geometric_two
    (fun _ => by positivity) (fun _ => by positivity)
  have bound := summable.sum_le_tsum profiles (fun _ _ => by positivity)
  have total := summable_geometric_two.tsum_mul_tsum summable_geometric_two summable
  rw [← total, tsum_geometric_two] at bound
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using bound

/-- Sum the original exceptional scalar rates uniformly over the original
natural-cap parameters and every finite set of distinct actual profiles.
The exact exceptional support is `Lambda <= m + 1`, not `Lambda <= m`.
Neither a whole-Q rate nor an actual integral estimate is a hypothesis. -/
theorem exists_pos_error_double_sum_le
    (d : ℕ) (atomConstant tau logPower D C13 : ℝ)
    (atomNonnegative : 0 ≤ atomConstant) (tauPositive : 0 < tau)
    (tauSmall : tau < 1) (c13Positive : 0 < C13)
    (atomSmall : atomConstant * tau ^ (1 / 180 : ℝ) ≤ 1 / 2) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ parameters : Proposition325Parameters,
      1 ≤ parameters.scaleDimension → parameters.epsilon ≤ epsilon0 →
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
  obtain ⟨logThreshold, logPositive, logBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal 2) ENNReal.ofReal_ne_top logPower (1 / (5 * C13)) 0
      (by positivity)
  obtain ⟨tailThreshold, tailPositive, tailBound⟩ :=
    exists_pos_error_tail_absorption tau D tauPositive tauSmall
  refine ⟨min logThreshold tailThreshold, lt_min logPositive tailPositive, ?_⟩
  intro parameters dimension small ell h profiles rootCap supported
  have positive := parameters.epsilon_positive
  have epsilonSmall := parameters.epsilon_lt_one.le
  have logSmall : parameters.epsilon ≤ logThreshold :=
    small.trans (min_le_left _ _)
  have tailSmall : parameters.epsilon ≤ tailThreshold :=
    small.trans (min_le_right _ _)
  have logReal : 2 * |Real.log parameters.epsilon| ^ logPower *
      parameters.epsilon ^ (1 / (5 * C13)) ≤ 1 := by
    have bound := logBound parameters.epsilon positive logSmall
    simp only [Real.rpow_zero, ENNReal.ofReal_one] at bound
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity)] at bound
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [ENNReal.ofReal_one] using bound
  let a := atomConstant * tau ^ (1 / 9 : ℝ)
  let b := |Real.log parameters.epsilon| ^ logPower *
    parameters.epsilon ^ (1 / (5 * C13))
  let base := parameters.epsilon ^ (2 * initialLinkUpsilon d / 5)
  let loss := parameters.epsilon ^ (-D * (h : ℝ))
  let tail := tau ^ ((19 / 180 : ℝ) * ((parameters.Lambda ell.1 : ℝ) - 1))
  have aNonnegative : 0 ≤ a :=
    mul_nonneg atomNonnegative (Real.rpow_nonneg tauPositive.le _)
  have bNonnegative : 0 ≤ b := by dsimp [b]; positivity
  have lossNonnegative : 0 ≤ loss := Real.rpow_nonneg positive.le _
  have tailNonnegative : 0 ≤ tail := Real.rpow_nonneg tauPositive.le _
  have baseSmall : base ≤ 1 :=
    Real.rpow_le_one positive.le epsilonSmall (by
      have := initialLinkUpsilon_pos d
      positivity)
  have aSmall : a ≤ (1 / 2 : ℝ) * tau ^ (19 / 180 : ℝ) := calc
    _ = (atomConstant * tau ^ (1 / 180 : ℝ)) * tau ^ (19 / 180 : ℝ) := by
      dsimp [a]
      rw [mul_assoc, ← Real.rpow_add tauPositive]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right atomSmall
      (Real.rpow_nonneg tauPositive.le _)
  have bSmall : b ≤ (1 / 2 : ℝ) := by
    dsimp [b]
    linarith
  have each (index : ℕ × ℕ) (member : index ∈ profiles) :
      base * a ^ index.1 * b ^ index.2 * loss ≤
        tail * loss * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) := by
    have atomLower : (parameters.Lambda ell.1 : ℝ) - 1 ≤ (index.1 : ℝ) := by
      have bound : (parameters.Lambda ell.1 : ℝ) ≤ ((index.1 + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (supported index member)
      push_cast at bound
      linarith
    have aPower : a ^ index.1 ≤ (1 / 2 : ℝ) ^ index.1 * tail := calc
      _ ≤ ((1 / 2 : ℝ) * tau ^ (19 / 180 : ℝ)) ^ index.1 :=
        pow_le_pow_left₀ aNonnegative aSmall _
      _ = (1 / 2 : ℝ) ^ index.1 * tau ^ ((19 / 180 : ℝ) * (index.1 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast tauPositive.le]
      _ ≤ (1 / 2 : ℝ) ^ index.1 * tail := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge tauPositive tauSmall.le
        exact mul_le_mul_of_nonneg_left atomLower (by norm_num)
    have bPower : b ^ index.2 ≤ (1 / 2 : ℝ) ^ index.2 :=
      pow_le_pow_left₀ bNonnegative bSmall _
    have productBound : a ^ index.1 * b ^ index.2 ≤
        ((1 / 2 : ℝ) ^ index.1 * tail) * (1 / 2 : ℝ) ^ index.2 :=
      mul_le_mul aPower bPower (pow_nonneg bNonnegative _)
        (mul_nonneg (by positivity) tailNonnegative)
    calc
      _ = (base * (a ^ index.1 * b ^ index.2)) * loss := by ring
      _ ≤ (1 * (((1 / 2 : ℝ) ^ index.1 * tail) *
          (1 / 2 : ℝ) ^ index.2)) * loss := by
        apply mul_le_mul_of_nonneg_right _ lossNonnegative
        exact mul_le_mul baseSmall productBound
          (mul_nonneg (pow_nonneg aNonnegative _) (pow_nonneg bNonnegative _))
          (by norm_num)
      _ = _ := by ring
  have realSum : (∑ index ∈ profiles, base * a ^ index.1 * b ^ index.2 * loss) ≤
      tau ^ ((parameters.Lambda ell.1 : ℝ) / 10) := calc
    _ ≤ ∑ index ∈ profiles,
        tail * loss * ((1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) :=
      Finset.sum_le_sum each
    _ = tail * loss *
        (∑ index ∈ profiles, (1 / 2 : ℝ) ^ index.1 * (1 / 2 : ℝ) ^ index.2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ tail * loss * 4 :=
      mul_le_mul_of_nonneg_left (finite_half_double_sum_le_four profiles)
        (mul_nonneg tailNonnegative lossNonnegative)
    _ = 4 * loss * tail := by ring
    _ ≤ _ := tailBound parameters dimension tailSmall ell h rootCap
  change (∑ index ∈ profiles,
    ENNReal.ofReal (base * a ^ index.1 * b ^ index.2 * loss)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun index _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg positive.le _)
      (pow_nonneg aNonnegative _)) (pow_nonneg bNonnegative _)) lossNonnegative)]
  exact ENNReal.ofReal_le_ofReal realSum

end
end Boltzmann.Estimates.Section6ErrorDoubleSum
