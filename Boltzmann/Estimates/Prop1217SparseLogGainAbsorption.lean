module

public import Boltzmann.Estimates.Prop1217ActualSparseLogFamilyCost

/-!
# One small-epsilon threshold absorbs every full-rho sparse-family cost

An explicit positive threshold, depending only on the logarithmic cost
exponent and the allocated gain margin, precedes epsilon and every rho.
The elementary bound log L <= 2 sqrt L gives the required exponential
payment. Zero rho is included, and the retained gain is arbitrary. This
scalar statement does not assume a final integral or a final cost bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- A fixed positive margin absorbs the logarithmic cost uniformly in the
original full-rho exponent, below one explicitly constructed threshold. -/
theorem q1217_exists_sparse_log_gain_absorption
    (exponent : ℕ) (retained margin : ℝ) (positive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero → ∀ rho : ℕ,
        |Real.log epsilon| ^ (exponent * rho) *
            Real.rpow epsilon ((retained + margin) * (rho : ℝ)) ≤
          Real.rpow epsilon (retained * (rho : ℝ)) := by
  let threshold : ℝ := max 2 ((2 * (exponent : ℝ) / margin) ^ 2)
  have thresholdPositive : 0 < threshold := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Real.exp (-threshold), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos thresholdPositive)
  · intro epsilon epsilonPositive small rho
    have logBound : Real.log epsilon ≤ -threshold := by
      have comparison := Real.log_le_log epsilonPositive small
      rwa [Real.log_exp] at comparison
    have logNegative : Real.log epsilon < 0 := logBound.trans_lt (neg_neg_of_pos thresholdPositive)
    let scale := |Real.log epsilon|
    have scaleEq : scale = -Real.log epsilon := abs_of_neg logNegative
    have large : threshold ≤ scale := by rw [scaleEq]; linarith
    have scalePositive : 0 < scale := thresholdPositive.trans_le large
    have rootPositive : 0 < Real.sqrt scale := Real.sqrt_pos.mpr scalePositive
    have rootBound : 2 * (exponent : ℝ) / margin ≤ Real.sqrt scale :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans large)
    have weightedRoot : 2 * (exponent : ℝ) ≤ margin * Real.sqrt scale := by
      have weighted := (div_le_iff₀ positive).mp rootBound
      simpa only [mul_comm] using weighted
    have logarithm : Real.log scale ≤ 2 * Real.sqrt scale := by
      have bound := Real.log_le_sub_one_of_pos rootPositive
      rw [Real.log_sqrt scalePositive.le] at bound
      linarith
    have logarithmicCost : (exponent : ℝ) * Real.log scale ≤ margin * scale := by
      have first := mul_le_mul_of_nonneg_left logarithm (Nat.cast_nonneg exponent)
      have second := mul_le_mul_of_nonneg_right weightedRoot rootPositive.le
      rw [mul_assoc margin, Real.mul_self_sqrt scalePositive.le] at second
      nlinarith
    have unit : scale ^ exponent * Real.rpow epsilon (retained + margin) ≤
        Real.rpow epsilon retained := by
      change scale ^ exponent * epsilon ^ (retained + margin) ≤ epsilon ^ retained
      rw [← Real.rpow_natCast scale exponent, Real.rpow_def_of_pos scalePositive,
        Real.rpow_def_of_pos epsilonPositive, Real.rpow_def_of_pos epsilonPositive,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [scaleEq] at logarithmicCost ⊢
      nlinarith
    have powers := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg scalePositive.le exponent)
        (Real.rpow_nonneg epsilonPositive.le _)) unit rho
    change (scale ^ exponent * epsilon ^ (retained + margin)) ^ rho ≤ (epsilon ^ retained) ^ rho at powers
    rw [mul_pow, ← pow_mul,
      ← Real.rpow_mul_natCast epsilonPositive.le (retained + margin) rho,
      ← Real.rpow_mul_natCast epsilonPositive.le retained rho] at powers
    exact powers

end Boltzmann.HardSphere
