module

public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorbing the original exceptional-tail loss

The original natural caps give `|log epsilon| < 2 * A ell` and
`A ell ^ 4 ≤ Lambda ell`. These suffice to absorb the root-dependent
epsilon loss while retaining the actual atom cutoff `m + 1 ≥ Lambda ell`.
The layer width is fixed before the epsilon threshold; no smallness of
the width is inferred from the parameter structure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ErrorTailAbsorption
open Boltzmann.Molecule

private theorem natural_caps (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    |Real.log parameters.epsilon| < 2 * (parameters.A ell.1 : ℝ) ∧
      (parameters.A ell.1 : ℝ) ^ 4 ≤ (parameters.Lambda ell.1 : ℝ) := by
  have terminal : (parameters.A parameters.L : ℝ) ≤ (parameters.A ell.1 : ℝ) := by
    exact_mod_cast parameters.terminal_le_A dimension (Finset.mem_Icc.mp ell.2).2
  have one : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  have floor : |Real.log parameters.epsilon| < (parameters.A parameters.L : ℝ) + 1 := by
    exact_mod_cast parameters.log_lt_A_terminal_succ
  refine ⟨by linarith, ?_⟩
  have powers : parameters.A ell.1 ^ 4 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 (Finset.mem_Icc.mp ell.2).2]
    exact pow_le_pow_right₀ (parameters.A_positive ell.1 (Finset.mem_Icc.mp ell.2).2) (by omega)
  exact_mod_cast powers

private theorem quartic_budget (t D F A : ℝ) (tPositive : 0 < t)
    (fNonnegative : 0 ≤ F)
    (large : max 1 (720 * max D 0 / t + 360 * F / t) ≤ A) :
    2 * max D 0 * A ^ 2 + F ≤ t * A ^ 4 / 180 := by
  have one : 1 ≤ A := (le_max_left _ _).trans large
  have square : A ≤ A ^ 2 := le_self_pow₀ one (by decide)
  have fourth : A ≤ A ^ 4 := le_self_pow₀ one (by decide)
  have threshold : 720 * max D 0 / t + 360 * F / t ≤ A :=
    (le_max_right _ _).trans large
  have dPart : 720 * max D 0 / t ≤ A :=
    (le_add_of_nonneg_right (div_nonneg (by positivity) tPositive.le)).trans threshold
  have fPart : 360 * F / t ≤ A :=
    (le_add_of_nonneg_left (div_nonneg (by positivity) tPositive.le)).trans threshold
  have dScaled : 720 * max D 0 ≤ t * A ^ 2 := calc
    _ ≤ A * t := (div_le_iff₀ tPositive).mp dPart
    _ ≤ A ^ 2 * t := mul_le_mul_of_nonneg_right square tPositive.le
    _ = _ := mul_comm _ _
  have dFourth := mul_le_mul_of_nonneg_right dScaled (sq_nonneg A)
  have first : 2 * max D 0 * A ^ 2 ≤ t * A ^ 4 / 360 := by
    nlinarith [dFourth]
  have fScaled : 360 * F ≤ t * A ^ 4 := calc
    _ ≤ A * t := (div_le_iff₀ tPositive).mp fPart
    _ ≤ A ^ 4 * t := mul_le_mul_of_nonneg_right fourth tPositive.le
    _ = _ := mul_comm _ _
  have second : F ≤ t * A ^ 4 / 360 := by linarith
  linarith

/-- One epsilon threshold absorbs the original exceptional-tail loss at
every positive layer of the original parameter family. The real subtraction
in `Lambda - 1` preserves the proved atom cutoff without strengthening it. -/
theorem exists_pos_error_tail_absorption (tau D : ℝ)
    (tauPositive : 0 < tau) (tauSmall : tau < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ ∀ parameters : Proposition325Parameters,
      1 ≤ parameters.scaleDimension → parameters.epsilon ≤ epsilon0 →
      ∀ (ell : PositiveCumulantLayerIndex parameters.L) (h : ℕ),
      h ≤ parameters.A ell.1 →
      4 * parameters.epsilon ^ (-D * (h : ℝ)) *
          tau ^ ((19 / 180 : ℝ) * ((parameters.Lambda ell.1 : ℝ) - 1)) ≤
        tau ^ ((parameters.Lambda ell.1 : ℝ) / 10) := by
  let t := -Real.log tau
  let F := Real.log 4 + (19 / 180 : ℝ) * t
  let R := max 1 (720 * max D 0 / t + 360 * F / t)
  have tPositive : 0 < t := neg_pos.mpr (Real.log_neg tauPositive tauSmall)
  have fPositive : 0 < F := by
    dsimp [F]
    exact add_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) tPositive)
  refine ⟨Real.exp (-2 * R), Real.exp_pos _, ?_⟩
  intro parameters dimension small ell h cap
  let q := |Real.log parameters.epsilon|
  let A := (parameters.A ell.1 : ℝ)
  let Lambda := (parameters.Lambda ell.1 : ℝ)
  have logNegative := Real.log_neg parameters.epsilon_positive parameters.epsilon_lt_one
  have qRead : q = -Real.log parameters.epsilon := abs_of_neg logNegative
  have logBound := Real.log_le_log parameters.epsilon_positive small
  rw [Real.log_exp] at logBound
  have qLarge : 2 * R ≤ q := by rw [qRead]; linarith
  obtain ⟨qCap, lambdaCap⟩ := natural_caps parameters dimension ell
  change q < 2 * A at qCap
  change A ^ 4 ≤ Lambda at lambdaCap
  have aLarge : R ≤ A := by linarith
  have budget := quartic_budget t D F A tPositive fPositive.le aLarge
  have aNonnegative : 0 ≤ A := Nat.cast_nonneg _
  have hCap : (h : ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast cap
  have hq : (h : ℝ) * q ≤ 2 * A ^ 2 := calc
    _ ≤ A * q := mul_le_mul_of_nonneg_right hCap (abs_nonneg _)
    _ ≤ A * (2 * A) := mul_le_mul_of_nonneg_left qCap.le aNonnegative
    _ = _ := by ring
  have dLoss : D * (h : ℝ) * q ≤ 2 * max D 0 * A ^ 2 := calc
    _ = D * ((h : ℝ) * q) := mul_assoc _ _ _
    _ ≤ max D 0 * ((h : ℝ) * q) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ ≤ max D 0 * (2 * A ^ 2) := mul_le_mul_of_nonneg_left hq (le_max_right _ _)
    _ = _ := by ring
  have loss : D * (h : ℝ) * q + F ≤ t * Lambda / 180 := calc
    _ ≤ 2 * max D 0 * A ^ 2 + F := add_le_add dLoss le_rfl
    _ ≤ t * A ^ 4 / 180 := budget
    _ ≤ t * Lambda / 180 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lambdaCap tPositive.le) (by norm_num)
  have exponent : Real.log 4 + Real.log parameters.epsilon * (-D * (h : ℝ)) +
      Real.log tau * ((19 / 180 : ℝ) * (Lambda - 1)) ≤
      Real.log tau * (Lambda / 10) := by
    dsimp [F, t] at loss
    rw [qRead] at loss
    nlinarith [loss]
  calc
    _ = Real.exp (Real.log 4 + Real.log parameters.epsilon * (-D * (h : ℝ)) +
        Real.log tau * ((19 / 180 : ℝ) * (Lambda - 1))) := by
      rw [Real.rpow_def_of_pos parameters.epsilon_positive, Real.rpow_def_of_pos tauPositive,
        Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    _ ≤ Real.exp (Real.log tau * (Lambda / 10)) := Real.exp_le_exp.mpr exponent
    _ = _ := (Real.rpow_def_of_pos tauPositive _).symm

end Boltzmann.Estimates.Section6ErrorTailAbsorption
