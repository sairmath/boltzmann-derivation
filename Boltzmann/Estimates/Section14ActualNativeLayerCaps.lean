module

public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales
public import Boltzmann.Estimates.Section14PaperOrderCutoff

/-!
# The actual natural source's cutoff and geometric tail

The original Proposition 3.25 parameters have the floor terminal cap.
Their natural current cap is bounded above by the unrounded real scale,
but is not identified with its ceiling. The finite positive order count
is the natural cap minus two; its first omitted order is the cap minus
one. A numerical threshold, chosen before the parameters' physical time,
pays that actual first omitted order's geometric tail.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

private theorem actualNativeLambda_eq_floor_pow
    (parameters : Proposition325Parameters) {d : ℕ}
    (compatible : parameters.DimensionCompatible d) {k : ℕ}
    (inRange : k ≤ parameters.L) :
    parameters.Lambda k = ⌊|Real.log parameters.epsilon|⌋₊ ^
      (((10 * d) ^ 2) ^ (parameters.L - k) * (10 * d)) := by
  have terminal : parameters.A parameters.L = ⌊|Real.log parameters.epsilon|⌋₊ := by
    apply le_antisymm
    · exact Nat.le_floor parameters.A_terminal_cast_le_log
    · exact (parameters.A_terminal_spec _).mpr (Nat.floor_le (abs_nonneg _))
  change parameters.scaleDimension = d at compatible
  rw [Estimates.proposition325_Lambda_eq_terminal_pow parameters inRange, compatible, terminal]

/-- The actual natural cap lies below the original unrounded real cap.
This is a proved inequality, not an equality of the two parameter models. -/
theorem section14_actualNativeLambda_le_real
    (parameters : Proposition325Parameters) {d : ℕ}
    (compatible : parameters.DimensionCompatible d) {k : ℕ}
    (inRange : k ≤ parameters.L) :
    (parameters.Lambda k : ℝ) ≤
      (Section10.RealScaleSequence.ofParameters d parameters.L parameters.epsilon).Lambda k := by
  rw [actualNativeLambda_eq_floor_pow parameters compatible inRange, Nat.cast_pow,
    Section10.RealScaleSequence.Lambda_eq_log_pow _ inRange]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (abs_nonneg _)) _

private theorem actualNativeLambda_lower
    (parameters : Proposition325Parameters) {d : ℕ} (hd : 2 ≤ d)
    (compatible : parameters.DimensionCompatible d) {k : ℕ}
    (inRange : k ≤ parameters.L) (large : 2 ≤ |Real.log parameters.epsilon|) :
    2 ≤ parameters.Lambda k ∧ |Real.log parameters.epsilon| ^ 2 ≤ (parameters.Lambda k : ℝ) := by
  let a := parameters.A parameters.L
  have aTwo : 2 ≤ a := (parameters.A_terminal_spec 2).mpr (by exact_mod_cast large)
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have logarithm : |Real.log parameters.epsilon| < (a : ℝ) + 1 := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using parameters.log_lt_A_terminal_succ
  have square : (a : ℝ) + 1 ≤ (a : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast aTwo
    nlinarith
  have logSquare : |Real.log parameters.epsilon| ^ 2 ≤ (a : ℝ) ^ 4 := by
    have bound := pow_le_pow_left₀ (abs_nonneg (Real.log parameters.epsilon))
      (logarithm.le.trans square) 2
    simpa only [← pow_mul] using bound
  let exponent := ((10 * d) ^ 2) ^ (parameters.L - k) * (10 * d)
  have exponentFour : 4 ≤ exponent := by
    have power : 1 ≤ ((10 * d) ^ 2) ^ (parameters.L - k) :=
      Nat.one_le_pow _ _ (by positivity)
    have dimension : 20 ≤ 10 * d := by omega
    dsimp only [exponent]
    nlinarith
  have lambdaRead : parameters.Lambda k = a ^ exponent := by
    change parameters.scaleDimension = d at compatible
    rw [Estimates.proposition325_Lambda_eq_terminal_pow parameters inRange, compatible]
  constructor
  · rw [lambdaRead]
    exact aTwo.trans (by
      have bound := pow_le_pow_right₀ (by omega : 1 ≤ a)
        (by omega : (1 : ℕ) ≤ exponent)
      simpa only [pow_one] using bound)
  · rw [lambdaRead, Nat.cast_pow]
    exact logSquare.trans (pow_le_pow_right₀ aOne exponentFour)

private theorem actualNativeOrder_succ {cap : ℕ} (two : 2 ≤ cap) :
    section14PaperTreeOrderCount (cap : ℝ) + 1 = cap - 1 := by
  have positive : 0 < cap - 1 := by omega
  have subtraction : (cap : ℝ) - 1 = ((cap - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ cap), Nat.cast_one]
  unfold section14PaperTreeOrderCount
  rw [subtraction, Nat.ceil_natCast]
  omega

/-- One numerical threshold pays the geometric tail at the actual natural
source's first omitted order. It precedes every original parameter record
and hence its time, width, density and layer. No tail or cap comparison is
an input assumption. -/
theorem section14_exists_actualNative_cutoff_tail_budget
    (d L : ℕ) (hd : 2 ≤ d) (R : ℝ) (nonnegative : 0 ≤ R) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ (parameters : Proposition325Parameters), parameters.DimensionCompatible d →
        parameters.L = L → parameters.epsilon ≤ epsilon₀ →
        ∀ k : ℕ, k ≤ L →
          2 * R * (1 / 2 : ℝ) ^
            (section14PaperTreeOrderCount (parameters.Lambda k : ℝ) + 1) ≤ parameters.epsilon := by
  let C := max 2 (4 / Real.log 2)
  have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have factorPositive : 0 < 2 * max 1 R :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨min (Real.exp (-C)) (1 / (2 * max 1 R)),
    lt_min (Real.exp_pos _) (one_div_pos.mpr factorPositive), ?_⟩
  intro parameters compatible sameLayers small k inRange
  have index : k ≤ parameters.L := by simpa only [sameLayers] using inRange
  let t := |Real.log parameters.epsilon|
  let N := parameters.Lambda k - 1
  have logarithm := Real.log_le_log parameters.epsilon_positive (small.trans (min_le_left _ _))
  rw [Real.log_exp] at logarithm
  have threshold : C ≤ t := (by linarith : C ≤ -Real.log parameters.epsilon).trans (neg_le_abs _)
  have large : 2 ≤ t := (le_max_left _ _).trans threshold
  have productLower : 4 ≤ Real.log 2 * t := by
    have := (div_le_iff₀ logPositive).mp ((le_max_right _ _).trans threshold)
    simpa only [mul_comm] using this
  have sourceLower := actualNativeLambda_lower parameters hd compatible index large
  have countRead := actualNativeOrder_succ sourceLower.1
  have predecessor : ((N : ℕ) : ℝ) = (parameters.Lambda k : ℝ) - 1 := by
    dsimp only [N]
    rw [Nat.cast_sub (by omega : 1 ≤ parameters.Lambda k), Nat.cast_one]
  have halfSquare : t * t / 2 ≤ (N : ℝ) := by
    have lower : t ^ 2 ≤ (parameters.Lambda k : ℝ) := sourceLower.2
    rw [predecessor]
    nlinarith
  have exponentLower : 2 * t ≤ Real.log 2 * (N : ℝ) := by
    have first := mul_le_mul_of_nonneg_right productLower (by linarith : 0 ≤ t)
    have second := mul_le_mul_of_nonneg_left halfSquare logPositive.le
    nlinarith
  have halfPower : (1 / 2 : ℝ) ^ N = Real.exp (-(Real.log 2) * (N : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have epsilonSquare : Real.exp (-2 * t) = parameters.epsilon ^ 2 := by
    have nonpositive : Real.log parameters.epsilon ≤ 0 := by
      have := le_max_left (2 : ℝ) (4 / Real.log 2)
      dsimp only [C] at logarithm
      linarith
    rw [show -2 * t = Real.log parameters.epsilon + Real.log parameters.epsilon by
      dsimp only [t]; rw [abs_of_nonpos nonpositive]; ring,
      Real.exp_add, Real.exp_log parameters.epsilon_positive, pow_two]
  have powerBound : (1 / 2 : ℝ) ^ N ≤ parameters.epsilon ^ 2 := by
    rw [halfPower, ← epsilonSquare]
    exact Real.exp_le_exp.mpr (by linarith)
  have factorSmall : 2 * R * parameters.epsilon ≤ 1 := by
    have first := (le_div_iff₀ factorPositive).mp (small.trans (min_le_right _ _))
    have second := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) R)
      parameters.epsilon_positive.le
    nlinarith
  rw [countRead]
  calc
    _ ≤ 2 * R * parameters.epsilon ^ 2 :=
      mul_le_mul_of_nonneg_left powerBound (by positivity)
    _ ≤ parameters.epsilon := by
      nlinarith [mul_le_mul_of_nonneg_right factorSmall parameters.epsilon_positive.le]

end

end Boltzmann.Molecule
