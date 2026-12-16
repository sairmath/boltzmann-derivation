module

public import Boltzmann.Estimates.Section6ActualResidualOrbitScalar
public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate

/-!
# Epsilon payment of the actual truncation-residual orbit count

Only the scalar finite-orbit count is paid here. The dimension, layer count,
and recollision cap are fixed before the small-epsilon threshold. The
particle budget is the actual truncation-top cap `P = 3 * Lambda ell`, not the
larger regular-class budget `Lambda ell ^ 2 * A ell`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualResidualOrbitEpsilonPayment

open Boltzmann.Molecule Boltzmann.Estimates.Section6ActualResidualOrbitScalar
open scoped ENNReal

noncomputable section

private def orbitLogExponent (d L : ℕ) : ℕ :=
  (((10 * d) ^ 2) ^ L) * (10 * d)

private theorem truncation_particle_budget_le_log
    (d L : ℕ) (hd : 2 ≤ d) (parameters : Proposition325Parameters)
    (dimension : parameters.DimensionCompatible d) (layers : parameters.L = L)
    (ell : ℕ) (bounded : ell ≤ parameters.L) :
    ((3 * parameters.Lambda ell : ℕ) : ℝ) ≤
      3 * |Real.log parameters.epsilon| ^ orbitLogExponent d L := by
  have dimensionEq : parameters.scaleDimension = d := dimension
  have dimensionPositive : 1 ≤ parameters.scaleDimension := by rw [dimensionEq]; omega
  have size := parameters.Lambda_le_terminal_pow_maximalLayerExponent dimensionPositive bounded
  have exponent : parameters.maximalLayerExponent * (10 * parameters.scaleDimension) =
      orbitLogExponent d L := by
    unfold Proposition325Parameters.maximalLayerExponent orbitLogExponent
    rw [dimensionEq, layers]
  calc
    ((3 * parameters.Lambda ell : ℕ) : ℝ) =
        3 * (parameters.Lambda ell : ℝ) := by push_cast; ring
    _ ≤ 3 * ((parameters.A parameters.L ^
          (parameters.maximalLayerExponent * (10 * parameters.scaleDimension)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by norm_num)
    _ ≤ 3 * |Real.log parameters.epsilon| ^ orbitLogExponent d L := by
      rw [exponent]
      exact mul_le_mul_of_nonneg_left
        (parameters.A_terminal_pow_cast_le_log_pow _) (by norm_num)

/-- At fixed `d`, `L`, and `Gamma`, one positive epsilon threshold pays the
entire actual residual-orbit count using five dimension-loss powers of the
truncation cap. No orbit count or epsilon inequality is a hypothesis. -/
theorem exists_pos_actualResidualOrbitCount_le_epsilonPower
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 → ∀ ell : ℕ, ell ≤ parameters.L →
        1 ≤ parameters.Lambda ell →
          let P := 3 * parameters.Lambda ell
          let B := 5 * (parameters.Gamma + 2) * (P + 1)
          ((2 * (P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ) ≤
            parameters.epsilon ^ (-((5 * (d - 1) * parameters.Lambda ell : ℕ) : ℤ)) := by
  let D := 20 * (Gamma + 2)
  let E := 100 * (Gamma + 2)
  let K := orbitLogExponent d L
  let rate : ℝ := -(((5 * (d - 1) : ℕ) : ℝ) / 3)
  have rateGap : rate < 0 := by
    have positiveRate : 0 < d - 1 := by omega
    dsimp [rate]
    exact neg_lt_zero.mpr (div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by norm_num) positiveRate))
      (by norm_num))
  obtain ⟨epsilon0, positiveThreshold, absorb⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal ((((3 * D : ℕ) : ℝ) ^ E))) ENNReal.ofReal_ne_top
      ((K * E : ℕ) : ℝ) 0 rate rateGap
  refine ⟨epsilon0, positiveThreshold, ?_⟩
  intro parameters dimension layers gamma small ell bounded positiveLambda
  let P := 3 * parameters.Lambda ell
  have positiveP : 1 ≤ P := by dsimp [P]; omega
  have logBound : (P : ℝ) ≤ 3 * |Real.log parameters.epsilon| ^ K :=
    truncation_particle_budget_le_log d L hd parameters dimension layers ell bounded
  have fixedENN := absorb parameters.epsilon parameters.epsilon_positive small
  rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, Real.rpow_natCast] at fixedENN
  rw [← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) E)] at fixedENN
  have fixedBase : (((3 * D : ℕ) : ℝ) ^ E) *
      |Real.log parameters.epsilon| ^ (K * E) ≤
        parameters.epsilon ^ rate :=
    (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg parameters.epsilon_positive.le _)).mp fixedENN
  have baseBound : ((D : ℝ) * (P : ℝ)) ^ E ≤ parameters.epsilon ^ rate := by
    have scaled : (D : ℝ) * (P : ℝ) ≤
        ((3 * D : ℕ) : ℝ) * |Real.log parameters.epsilon| ^ K := by
      calc
        _ ≤ (D : ℝ) * (3 * |Real.log parameters.epsilon| ^ K) :=
          mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg D)
        _ = ((3 * D : ℕ) : ℝ) * |Real.log parameters.epsilon| ^ K := by
          push_cast
          ring
    calc
      _ ≤ (((3 * D : ℕ) : ℝ) * |Real.log parameters.epsilon| ^ K) ^ E :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg P)) scaled E
      _ = (((3 * D : ℕ) : ℝ) ^ E) * |Real.log parameters.epsilon| ^ (K * E) := by
        rw [mul_pow, ← pow_mul]
      _ ≤ parameters.epsilon ^ rate := fixedBase
  have result :
      ((2 * (P + 1) * (5 * (Gamma + 2) * (P + 1) + 1) ^
        (8 * (5 * (Gamma + 2) * (P + 1)) + 4) : ℕ) : ℝ) ≤
          parameters.epsilon ^ (-((5 * (d - 1) * parameters.Lambda ell : ℕ) : ℤ)) := by
    calc
      _ ≤ (((D * P) ^ (E * P) : ℕ) : ℝ) := by
        exact_mod_cast residualOrbit_count_le_power Gamma P positiveP
      _ = (((D : ℝ) * (P : ℝ)) ^ E) ^ P := by
        rw [Nat.cast_pow, Nat.cast_mul, pow_mul]
      _ ≤ (parameters.epsilon ^ rate) ^ P :=
        pow_le_pow_left₀ (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg P)) E)
          baseBound P
      _ = parameters.epsilon ^ (-((5 * (d - 1) * parameters.Lambda ell : ℕ) : ℤ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul parameters.epsilon_positive.le,
          ← Real.rpow_intCast]
        congr 1
        dsimp [rate, P]
        push_cast
        ring
  simpa only [gamma] using result

end
end Boltzmann.Estimates.Section6ActualResidualOrbitEpsilonPayment
