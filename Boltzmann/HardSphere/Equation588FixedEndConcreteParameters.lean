module

public import Boltzmann.Molecule.Proposition325ParameterConstruction

/-!
# A concrete fixed-scale numerical window for the fixed-end obstruction

The existing fixed-scale constructor supplies a genuine parameter object
with d = 3, L = 2, tau = 1, epsilon = exp(-2), Gamma = 1 and Cstar = 1.
Its PUBLIC exact terminal-range specification proves the natural terminal
cap is exactly 2. The actual equation-(1.32) recurrences then prove every
positive layer has Lambda strictly greater than 1; no desired numerical
cap or nonempty parameter window is an additional hypothesis.

Source: complete Definition 1.6, printed pages 13--15. This is an explicit
instance of the fixed-scale Lean shell and its exact natural-floor range
semantics. It does NOT assert the unspecified qualitative hierarchies in
(1.31) or (1.33), allowed-dependency claims, sufficiently-small thresholds,
an analytic input or Section-4--5 dependency package, or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A completely explicit instance of the fixed-scale parameter shell,
not a claim about the paper's unquantified qualitative scale hierarchy. -/
def fixedEndConcreteParameters : Proposition325Parameters :=
  Proposition325Parameters.ofFixedScales 3 2 ⟨1, by norm_num⟩ (Real.exp (-2))
    (by norm_num) (Real.exp_pos _) (by rw [Real.exp_lt_one_iff]; norm_num)
    (by norm_num [Real.log_exp]) 1 (by norm_num) 1 (by norm_num)

/-- The actual second (and terminal) layer of this concrete parameter object. -/
def fixedEndConcreteLayer :
    PositiveCumulantLayerIndex fixedEndConcreteParameters.L :=
  ⟨2, by change 2 ∈ Finset.Icc 1 2; decide⟩

private theorem concrete_terminal_cap : fixedEndConcreteParameters.A 2 = 2 := by
  apply Nat.le_antisymm
  · have bound := fixedEndConcreteParameters.A_terminal_cast_le_log
    change (fixedEndConcreteParameters.A 2 : ℝ) ≤ |Real.log (Real.exp (-2))| at bound
    norm_num [Real.log_exp] at bound
    exact_mod_cast bound
  · apply (fixedEndConcreteParameters.A_terminal_spec 2).mpr
    change (2 : ℝ) ≤ |Real.log (Real.exp (-2))|
    norm_num [Real.log_exp]

private theorem concrete_terminal_lambda : 1 < fixedEndConcreteParameters.Lambda 2 := by
  have formula := fixedEndConcreteParameters.Lambda_eq 2 (by change 2 ≤ 2; omega)
  change fixedEndConcreteParameters.Lambda 2 =
    fixedEndConcreteParameters.A 2 ^ 30 at formula
  rw [formula, concrete_terminal_cap]
  exact one_lt_pow₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : (30 : ℕ) ≠ 0)

private theorem concrete_first_lambda : 1 < fixedEndConcreteParameters.Lambda 1 := by
  have previous := fixedEndConcreteParameters.A_previous_eq 2
    (by norm_num) (by change 2 ≤ 2; omega)
  change fixedEndConcreteParameters.A 1 =
    fixedEndConcreteParameters.Lambda 2 ^ 30 at previous
  have firstCap : 1 < fixedEndConcreteParameters.A 1 := by
    rw [previous]
    exact one_lt_pow₀ concrete_terminal_lambda (by norm_num : (30 : ℕ) ≠ 0)
  have formula := fixedEndConcreteParameters.Lambda_eq 1 (by change 1 ≤ 2; omega)
  change fixedEndConcreteParameters.Lambda 1 =
    fixedEndConcreteParameters.A 1 ^ 30 at formula
  rw [formula]
  exact one_lt_pow₀ firstCap (by norm_num : (30 : ℕ) ≠ 0)

/-- The actual two-layer window has exact terminal cap 2 and every
positive-layer Lambda strictly greater than 1, with no numerical premises. -/
theorem fixedEndConcreteParameters_window :
    2 ≤ fixedEndConcreteLayer.1 ∧
      fixedEndConcreteParameters.A fixedEndConcreteLayer.1 = 2 ∧
        ∀ piece : PositiveCumulantLayerIndex fixedEndConcreteLayer.1,
          1 < fixedEndConcreteParameters.Lambda piece.1 := by
  refine ⟨by change 2 ≤ 2; omega, concrete_terminal_cap, ?_⟩
  intro piece
  have bounds := Finset.mem_Icc.mp piece.2
  change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at bounds
  have choices : piece.1 = 1 ∨ piece.1 = 2 := by omega
  rcases choices with first | second
  · rw [first]
    exact concrete_first_lambda
  · rw [second]
    exact concrete_terminal_lambda

/-- The numerical window needed by the fixed-end source construction is
genuinely inhabited within the explicit fixed-scale shell. -/
theorem exists_fixedEndNumericalWindow :
    ∃ (parameters : Proposition325Parameters)
      (ell : PositiveCumulantLayerIndex parameters.L),
      2 ≤ ell.1 ∧ parameters.A ell.1 = 2 ∧
        ∀ piece : PositiveCumulantLayerIndex ell.1, 1 < parameters.Lambda piece.1 :=
  ⟨fixedEndConcreteParameters, fixedEndConcreteLayer,
    fixedEndConcreteParameters_window⟩

end

end Boltzmann.HardSphere
