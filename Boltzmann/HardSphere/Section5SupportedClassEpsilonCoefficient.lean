module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds

/-!
# Absorbing the actual supported-class coefficient in (5.46)

The dimension, layer count and recollision cap are fixed before choosing
one epsilon threshold. The original natural particle budget may vary with
epsilon. It is bounded by the existing fixed logarithmic power, and only
the resulting fixed base is passed to the logarithmic absorber. Raising
that base inequality to the original particle budget retains the exact
negative epsilon exponent required by the supported-class sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5SupportedClassEpsilonCoefficient

open Boltzmann.Molecule Boltzmann.Estimates
open scoped ENNReal

noncomputable section

private def coefficientBase (Gamma : ℕ) : ℕ := 20 * (Gamma + 2)
private def coefficientExponent (Gamma : ℕ) : ℕ := 100 * (Gamma + 2)
private def particleLogExponent (d L : ℕ) : ℕ := (20 * d + 1) * ((10 * d) ^ 2) ^ L

private theorem count_le_power (Gamma P : ℕ) (positiveP : 1 ≤ P) :
    let B := 5 * (Gamma + 2) * (P + 1)
    2 * (P + 1) * (B + 1) ^ (8 * B + 4) ≤
      (coefficientBase Gamma * P) ^ (coefficientExponent Gamma * P) := by
  let C := Gamma + 2
  let B := 5 * C * (P + 1)
  have positiveC : 2 ≤ C := by omega
  have cap : C ≤ C * P := by simpa using Nat.mul_le_mul_left C positiveP
  have particles : P ≤ C * P := by
    simpa using Nat.mul_le_mul_right P (by omega : 1 ≤ C)
  have prefactor : 2 * (P + 1) ≤ 20 * C * P := by nlinarith
  have base : B + 1 ≤ 20 * C * P := by dsimp [B]; nlinarith
  have exponent : 8 * B + 4 + 1 ≤ 100 * C * P := by dsimp [B]; nlinarith
  have positiveBase : 0 < 20 * C * P := by nlinarith
  change 2 * (P + 1) * (B + 1) ^ (8 * B + 4) ≤ (20 * C * P) ^ (100 * C * P)
  calc
    _ ≤ (20 * C * P) * (20 * C * P) ^ (8 * B + 4) :=
      Nat.mul_le_mul prefactor (Nat.pow_le_pow_left base _)
    _ = (20 * C * P) ^ (8 * B + 4 + 1) := (pow_succ' _ _).symm
    _ ≤ (20 * C * P) ^ (100 * C * P) := Nat.pow_le_pow_right positiveBase exponent

private theorem particle_budget_le_log (d L : ℕ) (hd : 2 ≤ d)
    (parameters : Proposition325Parameters)
    (dimension : parameters.DimensionCompatible d) (layers : parameters.L = L)
    (ell : ℕ) (bounded : ell ≤ parameters.L) :
    ((parameters.Lambda ell ^ 2 * parameters.A ell : ℕ) : ℝ) ≤
      |Real.log parameters.epsilon| ^ particleLogExponent d L := by
  have dimensionEq : parameters.scaleDimension = d := dimension
  have dimensionPositive : 1 ≤ parameters.scaleDimension := by rw [dimensionEq]; omega
  have size := parameters.A_mul_Lambda_sq_le dimensionPositive bounded
  have exponent : parameters.layerSizeExponent = particleLogExponent d L := by
    unfold Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
      particleLogExponent
    rw [dimensionEq, layers]
    ring
  calc
    ((parameters.Lambda ell ^ 2 * parameters.A ell : ℕ) : ℝ) =
        ((parameters.A ell * parameters.Lambda ell ^ 2 : ℕ) : ℝ) := by rw [Nat.mul_comm]
    _ ≤ ((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) := by
      exact_mod_cast size
    _ ≤ |Real.log parameters.epsilon| ^ parameters.layerSizeExponent :=
      parameters.A_terminal_pow_cast_le_log_pow _
    _ = |Real.log parameters.epsilon| ^ particleLogExponent d L := by rw [exponent]

/-- At fixed dimension, layer count and recollision cap, one positive
threshold absorbs the complete supported regular-plus-error class count.
All supplied parameter blocks retain their exact natural scale recurrences;
no count, logarithmic comparison or desired coefficient bound is assumed. -/
theorem exists_pos_supportedClassEpsilonCoefficient (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 → ∀ ell : ℕ, ell ≤ parameters.L →
          let P := parameters.Lambda ell ^ 2 * parameters.A ell
          let B := 5 * (parameters.Gamma + 2) * (P + 1)
          ((2 * (P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ) ≤
            parameters.epsilon ^ (-(((d - 1 : ℕ) : ℝ) * (P : ℝ))) := by
  let D := coefficientBase Gamma
  let E := coefficientExponent Gamma
  let K := particleLogExponent d L
  have rateGap : -((d - 1 : ℕ) : ℝ) < 0 := by
    have positiveRate : 0 < d - 1 := by omega
    exact neg_lt_zero.mpr (Nat.cast_pos.mpr positiveRate)
  obtain ⟨epsilon0, positiveThreshold, absorb⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal ((D : ℝ) ^ E)) ENNReal.ofReal_ne_top ((K * E : ℕ) : ℝ)
      0 (-((d - 1 : ℕ) : ℝ)) rateGap
  refine ⟨epsilon0, positiveThreshold, ?_⟩
  intro parameters dimension layers gamma small ell bounded
  let P := parameters.Lambda ell ^ 2 * parameters.A ell
  have positiveA : 0 < parameters.A ell := parameters.A_positive ell bounded
  have positiveLambda : 0 < parameters.Lambda ell := by
    rw [parameters.Lambda_eq ell bounded]
    exact pow_pos positiveA _
  have positiveP : 1 ≤ P := Nat.succ_le_of_lt (by
    change 0 < parameters.Lambda ell ^ 2 * parameters.A ell
    exact Nat.mul_pos (pow_pos positiveLambda _) positiveA)
  have logBound : (P : ℝ) ≤ |Real.log parameters.epsilon| ^ K :=
    particle_budget_le_log d L hd parameters dimension layers ell bounded
  have fixedENN := absorb parameters.epsilon parameters.epsilon_positive small
  rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, Real.rpow_natCast] at fixedENN
  rw [← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg D) E)] at fixedENN
  have fixedBase : (D : ℝ) ^ E * |Real.log parameters.epsilon| ^ (K * E) ≤
      parameters.epsilon ^ (-((d - 1 : ℕ) : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg parameters.epsilon_positive.le _)).mp fixedENN
  have baseBound : ((D : ℝ) * (P : ℝ)) ^ E ≤
      parameters.epsilon ^ (-((d - 1 : ℕ) : ℝ)) := by
    calc
      ((D : ℝ) * (P : ℝ)) ^ E = (D : ℝ) ^ E * (P : ℝ) ^ E := mul_pow _ _ _
      _ ≤ (D : ℝ) ^ E * (|Real.log parameters.epsilon| ^ K) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg P) logBound E)
          (pow_nonneg (Nat.cast_nonneg D) E)
      _ = (D : ℝ) ^ E * |Real.log parameters.epsilon| ^ (K * E) := by rw [← pow_mul]
      _ ≤ parameters.epsilon ^ (-((d - 1 : ℕ) : ℝ)) := fixedBase
  have result :
      ((2 * (P + 1) * (5 * (Gamma + 2) * (P + 1) + 1) ^
        (8 * (5 * (Gamma + 2) * (P + 1)) + 4) : ℕ) : ℝ) ≤
      parameters.epsilon ^ (-(((d - 1 : ℕ) : ℝ) * (P : ℝ))) := by
    calc
      _ ≤ (((D * P) ^ (E * P) : ℕ) : ℝ) := by
        exact_mod_cast count_le_power Gamma P positiveP
      _ = (((D : ℝ) * (P : ℝ)) ^ E) ^ P := by
        rw [Nat.cast_pow, Nat.cast_mul, pow_mul]
      _ ≤ (parameters.epsilon ^ (-((d - 1 : ℕ) : ℝ))) ^ P :=
        pow_le_pow_left₀ (pow_nonneg (mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg P)) E) baseBound P
      _ = parameters.epsilon ^ (-(((d - 1 : ℕ) : ℝ) * (P : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul parameters.epsilon_positive.le]
        congr 1
        ring
  simpa only [gamma] using result

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5SupportedClassEpsilonCoefficient
