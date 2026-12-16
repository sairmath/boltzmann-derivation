module

public import Boltzmann.Estimates.Section14PaperOrderCutoff

/-! # P14.5: the actual real cutoff absorbs the original geometric tail -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- A diameter threshold chosen before the layer absorbs the geometric
tail at the ACTUAL real equation-(1.32) cutoff. Its integer exponent is
the ceiling only after evaluating Lambda-1. Consumer: F(rem) in (14.17),
the leading comparison (14.27), then P6.1/Theorem 1. -/
theorem section14_exists_actual_cutoff_tail_budget (d L : ℕ) (hd : 0 < d)
    (R : ℝ) (nonnegative : 0 ≤ R) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ k : ℕ, k ≤ L →
        2*R*(1/2 : ℝ)^⌈(Section10.RealScaleSequence.ofParameters d L epsilon).Lambda k-1⌉₊ ≤ epsilon := by
  let C := max 2 (4/Real.log 2)
  have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have factorPositive : 0 < 2*max 1 R := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨min (Real.exp (-C)) (1/(2*max 1 R)),
    lt_min (Real.exp_pos _) (one_div_pos.mpr factorPositive), ?_⟩
  intro epsilon positive small k inRange
  let t := |Real.log epsilon|
  let Lambda := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda k
  let N := ⌈Lambda-1⌉₊
  have logarithm := Real.log_le_log positive (small.trans (min_le_left _ _))
  rw [Real.log_exp] at logarithm
  have threshold : C ≤ t := (by linarith : C ≤ -Real.log epsilon).trans (neg_le_abs _)
  have large : 2 ≤ t := (le_max_left _ _).trans threshold
  have productLower : 4 ≤ Real.log 2*t := by
    have := (div_le_iff₀ logPositive).mp ((le_max_right _ _).trans threshold)
    simpa only [mul_comm] using this
  have exponent : 2 ≤ ((10*d)^2)^(L-k)*(10*d) := by
    have power : 1 ≤ ((10*d)^2)^(L-k) := Nat.one_le_pow _ _ (by positivity)
    nlinarith
  have lambdaLower : t^2 ≤ Lambda := by
    dsimp only [Lambda]
    rw [(Section10.RealScaleSequence.ofParameters d L epsilon).Lambda_eq_log_pow inRange]
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) exponent
  have ceilLower : Lambda-1 ≤ (N : ℝ) := Nat.le_ceil _
  have halfSquare : t*t/2 ≤ (N : ℝ) := by nlinarith
  have exponentLower : 2*t ≤ Real.log 2*(N : ℝ) := by
    have first := mul_le_mul_of_nonneg_right productLower (by linarith : 0 ≤ t)
    have second := mul_le_mul_of_nonneg_left halfSquare logPositive.le
    nlinarith
  have halfPower : (1/2 : ℝ)^N = Real.exp (-(Real.log 2)*(N : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have epsilonSquare : Real.exp (-2*t) = epsilon^2 := by
    have nonpositive : Real.log epsilon ≤ 0 := by
      have := le_max_left (2 : ℝ) (4/Real.log 2)
      dsimp only [C] at logarithm
      linarith
    rw [show -2*t = Real.log epsilon+Real.log epsilon by
      dsimp only [t]; rw [abs_of_nonpos nonpositive]; ring,
      Real.exp_add, Real.exp_log positive, pow_two]
  have powerBound : (1/2 : ℝ)^N ≤ epsilon^2 := by
    rw [halfPower, ← epsilonSquare]
    exact Real.exp_le_exp.mpr (by linarith)
  have factorSmall : 2*R*epsilon ≤ 1 := by
    have first := (le_div_iff₀ factorPositive).mp (small.trans (min_le_right _ _))
    have second := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) R) positive.le
    nlinarith
  calc
    _ ≤ 2*R*epsilon^2 := mul_le_mul_of_nonneg_left powerBound (by positivity)
    _ ≤ epsilon := by nlinarith [mul_le_mul_of_nonneg_right factorSmall positive.le]

end
end Boltzmann.Molecule
