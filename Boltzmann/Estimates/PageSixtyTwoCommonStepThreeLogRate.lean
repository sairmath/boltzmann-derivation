module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-neutral page-62 Step-3 logarithmic threshold

## Source map and exact dependencies

Definition 1.6, equations (1.32) and (1.34) on printed page 14 give the
natural terminal cap, terminal weight 9 * beta / 20, and terminal exponent
(9 / 10) * theta_0.  Proposition 6.1 on printed page 61 supplies the final
one-particle approximation gap.  Step 3 on printed page 62 expands the
terminal tensor difference into the exact particle factor, mass-bound power,
and one-particle gap used below.

The scalar theorem is independent of either context representation.  Its
existing fully qualified name, signature, and proof body move here unchanged.
The two new endpoint theorems quantify over arbitrary supplied
MainEstimateCommonContext values.  The threshold fixes the dimension,
positive theorem weight, and target rate before the context and its epsilon
vary.  The source rate is exactly (9 / 10) * paperThetaZero d, and the target
rate must be strictly smaller.

The quantified positive-epsilon threshold is a Lean-derived consequence of
the page-62 scalar absorption argument and is not stated verbatim in the
paper.  The supplied parameter record retains the full A_terminal_spec.  The
uniform endpoint uses only A_terminal_cast_le_log, namely
(A_L : Real) <= |log epsilon|; it neither identifies the natural cap with a
real number nor uses the strict successor consequence.  The seven lexical
imports are the direct owners of the paper sequences, Maxwellian constant,
generic logarithmic absorber, common budget, common context, layer
projections, and terminal-cap bridge.

## Representation boundary and nonclaims

The statements are all-dimensional: no lattice-cover hypothesis or upper
dimension bound is assumed.

This module imports no legacy rate module and constructs no context,
parameter hierarchy, rate allocation, combined threshold, Formulae package,
high-dimensional remainder estimate, Proposition 5.18 result, uniform-time
statement, or Theorem 1 conclusion.  It supplies no reverse representation
map and derives no termwise fact from an aggregate inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem one_add_pow_le_exp_one_of_nat_mul_le_one
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (n : ℕ)
    (hsmall : (n : ℝ≥0∞) * x ≤ 1) :
    (1 + x) ^ (n - 1) ≤ ENNReal.ofReal (Real.exp 1) := by
  have hone_add : 1 + x ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
  have hleft : (1 + x) ^ (n - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top hone_add
  apply (ENNReal.toReal_le_toReal hleft ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hx,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg 1)]
  have hnx : (n : ℝ) * x.toReal ≤ 1 := by
    have hbound := ENNReal.toReal_mono ENNReal.one_ne_top hsmall
    simpa [ENNReal.toReal_mul] using hbound
  have hsub : ((n - 1 : ℕ) : ℝ) * x.toReal ≤ 1 := by
    apply le_trans _ hnx
    gcongr
    exact Nat.sub_le n 1
  calc
    (1 + x.toReal) ^ (n - 1) =
        ∏ _i ∈ Finset.range (n - 1), (1 + x.toReal) := by simp
    _ ≤ Real.exp (∑ _i ∈ Finset.range (n - 1), x.toReal) := by
      exact Real.prod_one_add_le_exp_sum _
        (fun _ ↦ ENNReal.toReal_nonneg)
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * x.toReal) := by simp
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsub

private theorem terminalTensorBudget_le_of_small_and_decay
    (constant : ℝ≥0∞) (hconstant : constant ≠ ⊤)
    {epsilon alpha rho : ℝ}
    (n : ℕ) (hn : (n : ℝ) ≤ |Real.log epsilon|)
    (hsmall :
      constant * ENNReal.ofReal (|Real.log epsilon| ^ (1 : ℝ)) *
          ENNReal.ofReal (epsilon ^ alpha) ≤ 1)
    (hdecay :
      ENNReal.ofReal (Real.exp 1) * constant *
          ENNReal.ofReal (|Real.log epsilon| ^ (1 : ℝ)) *
          ENNReal.ofReal (epsilon ^ alpha) ≤
        ENNReal.ofReal (epsilon ^ rho)) :
    (n : ℝ≥0∞) *
        (1 + constant * ENNReal.ofReal (epsilon ^ alpha)) ^ (n - 1) *
        (constant * ENNReal.ofReal (epsilon ^ alpha)) ≤
      ENNReal.ofReal (epsilon ^ rho) := by
  let x : ℝ≥0∞ := constant * ENNReal.ofReal (epsilon ^ alpha)
  have hx : x ≠ ⊤ := ENNReal.mul_ne_top hconstant ENNReal.ofReal_ne_top
  have hn_ennreal : (n : ℝ≥0∞) ≤ ENNReal.ofReal |Real.log epsilon| := by
    simpa using ENNReal.ofReal_le_ofReal hn
  have hlog_one :
      ENNReal.ofReal (|Real.log epsilon| ^ (1 : ℝ)) =
        ENNReal.ofReal |Real.log epsilon| := by simp
  have hnx : (n : ℝ≥0∞) * x ≤ 1 := by
    calc
      (n : ℝ≥0∞) * x ≤
          ENNReal.ofReal |Real.log epsilon| * x := by gcongr
      _ = constant * ENNReal.ofReal (|Real.log epsilon| ^ (1 : ℝ)) *
          ENNReal.ofReal (epsilon ^ alpha) := by
        simp only [x, hlog_one]
        ac_rfl
      _ ≤ 1 := hsmall
  have hmass := one_add_pow_le_exp_one_of_nat_mul_le_one hx n hnx
  calc
    (n : ℝ≥0∞) * (1 + x) ^ (n - 1) * x ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp 1) * x := by gcongr
    _ ≤ ENNReal.ofReal |Real.log epsilon| *
        ENNReal.ofReal (Real.exp 1) * x := by gcongr
    _ = ENNReal.ofReal (Real.exp 1) * constant *
          ENNReal.ofReal (|Real.log epsilon| ^ (1 : ℝ)) *
          ENNReal.ofReal (epsilon ^ alpha) := by
        simp only [x, hlog_one]
        ac_rfl
    _ ≤ ENNReal.ofReal (epsilon ^ rho) := hdecay

/-- A finite one-particle constant with positive source exponent is uniformly
absorbed under every logarithmic natural-number cap at each strictly weaker
target exponent.  The constant and exponents precede the chosen threshold,
and epsilon and the capped particle number vary afterward. -/
theorem exists_pos_terminalTensorLogCap_le_epsilonPower
    (constant : ℝ≥0∞) (hconstant : constant ≠ ⊤)
    {alpha rho : ℝ} (halpha : 0 < alpha) (hrho : rho < alpha) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
        (n : ℝ) ≤ |Real.log ε| →
        (n : ℝ≥0∞) *
            (1 + constant * ENNReal.ofReal (ε ^ alpha)) ^ (n - 1) *
            (constant * ENNReal.ofReal (ε ^ alpha)) ≤
          ENNReal.ofReal (ε ^ rho) := by
  obtain ⟨εsmall, hεsmall, hsmall⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant hconstant 1 alpha 0 halpha
  have hexpConstant : ENNReal.ofReal (Real.exp 1) * constant ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hconstant
  obtain ⟨εdecay, hεdecay, hdecay⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal (Real.exp 1) * constant) hexpConstant 1 alpha rho hrho
  refine ⟨min εsmall εdecay, lt_min hεsmall hεdecay, ?_⟩
  intro ε hε hε₀ n hn
  apply terminalTensorBudget_le_of_small_and_decay constant hconstant n hn
  · simpa using hsmall ε hε (hε₀.trans (min_le_left _ _))
  · simpa [mul_assoc] using hdecay ε hε (hε₀.trans (min_le_right _ _))

private def commonFinalStepThreeConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (9 * beta / 20) d

private theorem commonFinalOneParticleGap_eq_terminalFormula
    (ctx : MainEstimateCommonContext d) :
    commonFinalOneParticleGap ctx =
      commonFinalStepThreeConstant d ctx.beta *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (9 / 10 * paperThetaZero d)) := by
  unfold commonFinalOneParticleGap commonFinalStepThreeConstant
  rw [show ctx.weight ctx.layerCount = 9 * ctx.beta / 20 by
      exact layerBeta_last ctx.layerCount ctx.beta,
    show ctx.exponent ctx.layerCount = 9 / 10 * paperThetaZero d by
      exact layerTheta_last ctx.layerCount d]
  ac_rfl

/-- Consume an exact logarithmic-cap scalar estimate after exposing the
terminal weight and exponent in the named common Step-3 budget. -/
theorem commonFinalStepThreeBudget_terminal_le_of_logCapScalar
    {ctx : MainEstimateCommonContext d} {targetRate : ℝ}
    (hscalar :
      (ctx.parameters.A ctx.layerCount : ℝ≥0∞) *
          (1 +
              (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
                gaussianMass (9 * ctx.beta / 20) d) *
              ENNReal.ofReal
                (ctx.parameters.epsilon ^
                  (9 / 10 * paperThetaZero d))) ^
            (ctx.parameters.A ctx.layerCount - 1) *
          ((volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
              gaussianMass (9 * ctx.beta / 20) d) *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^
                (9 / 10 * paperThetaZero d))) ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate)) :
    commonFinalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  rw [commonFinalStepThreeBudget, commonFinalMassBound,
    commonFinalOneParticleGap_eq_terminalFormula]
  exact hscalar

/-- Fixed dimension, positive theorem weight, and target rate strictly below
the terminal exponent determine one threshold before the common context and
its epsilon vary. -/
theorem exists_pos_commonFinalStepThreeBudget_terminal_le_epsilonPower
    (d : ℕ) (beta targetRate : ℝ) (hbeta : 0 < beta)
    (hrate : targetRate < 9 / 10 * paperThetaZero d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d, ctx.beta = beta →
        ctx.parameters.epsilon ≤ ε₀ →
          commonFinalStepThreeBudget ctx
              (ctx.parameters.A ctx.layerCount) ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := commonFinalStepThreeConstant d beta
  have hterminalWeight : 0 < 9 * beta / 20 := by nlinarith
  have hconstant : constant ≠ ⊤ := by
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (gaussianMass_ne_top hterminalWeight d)
  have halpha : 0 < 9 / 10 * paperThetaZero d :=
    mul_pos (by norm_num) (paperThetaZero_pos d)
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_terminalTensorLogCap_le_epsilonPower
      constant hconstant halpha hrate
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxBeta hε₀
  apply commonFinalStepThreeBudget_terminal_le_of_logCapScalar
  have hcap :
      (ctx.parameters.A ctx.layerCount : ℝ) ≤
        |Real.log ctx.parameters.epsilon| :=
    ctx.parameters.A_terminal_cast_le_log
  have hbound := hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀
    (ctx.parameters.A ctx.layerCount) hcap
  simpa [constant, commonFinalStepThreeConstant, hctxBeta] using hbound

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_terminalTensorLogCap_le_epsilonPower
#print axioms Boltzmann.Estimates.commonFinalStepThreeBudget_terminal_le_of_logCapScalar
#print axioms Boltzmann.Estimates.exists_pos_commonFinalStepThreeBudget_terminal_le_epsilonPower
