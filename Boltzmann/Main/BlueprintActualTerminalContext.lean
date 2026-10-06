module

public import Boltzmann.Main.BlueprintTheoremOneContract
public import Boltzmann.Molecule.Proposition325ParameterConstruction
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps

/-!
# Actual positive-time parameter contexts from fixed scales

The consumer is the positive-time context in `BlueprintTheoremOneContract`.
The existing `Proposition325Parameters.ofPositiveTimeFixedScales` supplies
the SAME natural-floor caps, exact recurrences and physical width `t / L`.
Only parameter qualifications are produced here: one epsilon threshold
precedes every positive physical time, the original final clock is `t`, and
every used cluster cap is at least two. Geometry is the existing actual
native geometry and the contact convention is the approved `.near` choice.

No initial law, native bound, class-integral rate or terminal producer is
assumed or produced. The fixed numerical upper width does not change the
physical width and is not used to infer an error estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualTerminalContext

open Boltzmann.Molecule Boltzmann.Estimates
open Section14ActualFNativePaperStep
open scoped NNReal

noncomputable section

private theorem two_le_Lambda_of_log
    (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (logLarge : (2 : ℝ) ≤ |Real.log parameters.epsilon|)
    (n : ℕ) (bounded : n ≤ parameters.L) :
    2 ≤ parameters.Lambda n := by
  have terminalTwo : 2 ≤ parameters.A parameters.L :=
    (parameters.A_terminal_spec 2).mpr logLarge
  exact terminalTwo.trans ((parameters.terminal_le_A dimension bounded).trans
    (parameters.A_le_Lambda dimension bounded))

/-- The original fixed-scale parameter constructor, specialized to the
current physical time and qualified by one explicit epsilon threshold. -/
def ofFixedScales
    (d : ℕ) (scales : BlueprintTheoremOneScales) (hd : 2 ≤ d)
    (epsilon time : ℝ) (positiveEpsilon : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-2)) (positiveTime : 0 < time)
    (timeBound : time.toNNReal ≤ (scales.L : ℝ≥0) * scales.tauMax.1) :
    BlueprintActualTerminalContext d epsilon time scales := by
  have epsilonLtOne : epsilon < 1 :=
    small.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have logBound : Real.log epsilon ≤ -2 := by
    have bound := Real.log_le_log positiveEpsilon small
    simpa only [Real.log_exp] using bound
  have logLarge : (2 : ℝ) ≤ |Real.log epsilon| := by
    have lower := neg_le_abs (Real.log epsilon)
    linarith
  have positiveLayers : (0 : ℝ≥0) < (scales.L : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one scales.L_positive)
  let selectedTime : Set.Ioc (0 : ℝ≥0)
      ((scales.L : ℝ≥0) * scales.tauMax.1) :=
    ⟨time.toNNReal, Real.toNNReal_pos.mpr positiveTime, timeBound⟩
  let parameters := Proposition325Parameters.ofPositiveTimeFixedScales
    d scales.L ((scales.L : ℝ≥0) * scales.tauMax.1) epsilon
    scales.L_positive positiveEpsilon epsilonLtOne (by linarith : 1 ≤ |Real.log epsilon|)
    scales.Gamma scales.Gamma_positive scales.C14 scales.C14_positive selectedTime
  exact {
    parameters := parameters
    compatible := rfl
    epsilon_eq := rfl
    layerCount_eq := rfl
    Gamma_eq := rfl
    Cstar_eq := rfl
    width_le := by
      change time.toNNReal / (scales.L : ℝ≥0) ≤ scales.tauMax.1
      exact (div_le_iff₀ positiveLayers).mpr (by simpa only [mul_comm] using timeBound)
    finalTime_eq := by
      change (scales.L : ℝ≥0) * (time.toNNReal / (scales.L : ℝ≥0)) = time.toNNReal
      exact mul_div_cancel₀ _ positiveLayers.ne'
    two := by
      intro n _positive bounded
      exact two_le_Lambda_of_log parameters
        (by change 1 ≤ d; omega)
        (by change (2 : ℝ) ≤ |Real.log epsilon|; exact logLarge) n bounded
    geometry := actualNativeRecursionGeometry parameters
    convention := .near }

/-- One threshold, chosen before epsilon and every positive physical time,
produces the same fixed-scale context with its actual geometry and clock. -/
theorem exists_pos_ofFixedScales
    (d : ℕ) (scales : BlueprintTheoremOneScales) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ time : ℝ, 0 < time →
          time.toNNReal ≤ (scales.L : ℝ≥0) * scales.tauMax.1 →
            ∃ ctx : BlueprintActualTerminalContext d epsilon time scales,
              ctx.parameters.tau.1 = time.toNNReal / (scales.L : ℝ≥0) ∧
                ctx.geometry = actualNativeRecursionGeometry ctx.parameters ∧
                  ctx.convention = .near := by
  refine ⟨Real.exp (-2), Real.exp_pos _, ?_⟩
  intro epsilon positiveEpsilon small time positiveTime timeBound
  let ctx := ofFixedScales d scales hd epsilon time positiveEpsilon small positiveTime timeBound
  refine ⟨ctx, ?_, ?_, ?_⟩ <;> rfl

end

end Boltzmann.Main.BlueprintActualTerminalContext
