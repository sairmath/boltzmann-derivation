module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-neutral page-62 Step-4 logarithmic threshold

## Source map and exact dependencies

Definition 1.6 and equations (1.32) and (1.34) on printed page 14 supply the
natural terminal cap and layer sequences.  Proposition 6.2, equation (6.3),
on printed page 61 is the upstream source of the cumulant exponent
`mainEstimateBaseExponent d = 3 ^ (-(d + 2))` together with the
`(Cstar 14)⁻¹` gain.  Step 4 on printed page 62 leaves the exact two-gap
binomial term controlled below.  This module does not prove Proposition 6.2
or construct its estimate package.

The context-free absorber keeps its existing fully qualified name, signature,
and proof body.  The two new endpoint theorems range over arbitrary supplied
`MainEstimateCommonContext` values.  They retain `commonFinalMassBound`,
the terminal Gaussian weight `9 * beta / 20`, the terminal exponent
`9 / 10 * paperThetaZero d`, the `Cstar 14` inverse exponent, and the
natural terminal cap.  Fixed dimension, positive beta, positive `Cstar 14`,
and a target rate strictly below `mainEstimateBaseExponent d` precede the
chosen threshold; the compatible context and its epsilon vary afterward.

The quantified positive-epsilon threshold is a Lean-derived consequence of
the page-62 Step-4 absorption argument and is not stated verbatim in the
paper.  The supplied parameter record retains the full `A_terminal_spec`,
while the endpoint uses only `A_terminal_cast_le_log`,
`(A_L : Real) <= |log epsilon|`; it uses neither the strict successor
direction nor equality with the real logarithm.  The statements are
all-dimensional and require no lattice-cover or upper-dimension hypothesis.

## Representation boundary and nonclaims

The eight lexical imports are the direct owners of the paper sequences, base
exponent, Maxwellian constant, generic logarithmic absorber, common terminal
budget, common context, layer projections, and cumulant parameters.  This
module imports no legacy rate module and constructs no context, parameter
hierarchy, rate allocation, combined threshold, Formulae package,
high-dimensional remainder estimate, Proposition 5.18 result, uniform-time
statement, or Theorem 1 conclusion.  It supplies no reverse representation
map and derives no termwise fact from an aggregate inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem one_add_pow_le_exp_two_of_nat_mul_le_two
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (n : ℕ)
    (hsmall : (n : ℝ≥0∞) * x ≤ 2) :
    (1 + x) ^ n ≤ ENNReal.ofReal (Real.exp 2) := by
  have hone_add : 1 + x ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
  have hleft : (1 + x) ^ n ≠ ⊤ := ENNReal.pow_ne_top hone_add
  apply (ENNReal.toReal_le_toReal hleft ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top hx,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg 2)]
  have hnx : (n : ℝ) * x.toReal ≤ 2 := by
    have hbound :=
      ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hsmall
    norm_num [ENNReal.toReal_mul] at hbound ⊢
    exact hbound
  calc
    (1 + x.toReal) ^ n =
        ∏ _i ∈ Finset.range n, (1 + x.toReal) := by simp
    _ ≤ Real.exp (∑ _i ∈ Finset.range n, x.toReal) := by
      exact Real.prod_one_add_le_exp_sum _
        (fun _ ↦ ENNReal.toReal_nonneg)
    _ = Real.exp ((n : ℝ) * x.toReal) := by simp
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hnx

/-- Two finite positive-power perturbations of one have a uniformly bounded
natural power under a logarithmic cap.  Multiplying by a stronger source power
then reaches every strictly weaker target power below one positive threshold.
All constants and rates precede the varying epsilon and natural cap. -/
theorem exists_pos_logCap_twoGapBinomial_le_epsilonPower
    (constant₁ constant₂ : ℝ≥0∞)
    (hconstant₁ : constant₁ ≠ ⊤) (hconstant₂ : constant₂ ≠ ⊤)
    {alpha₁ alpha₂ sourceRate targetRate : ℝ}
    (halpha₁ : 0 < alpha₁) (halpha₂ : 0 < alpha₂)
    (hrate : targetRate < sourceRate) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
        (n : ℝ) ≤ |Real.log ε| →
        ENNReal.ofReal (ε ^ sourceRate) *
            (1 + constant₁ * ENNReal.ofReal (ε ^ alpha₁) +
              constant₂ * ENNReal.ofReal (ε ^ alpha₂)) ^ n ≤
          ENNReal.ofReal (ε ^ targetRate) := by
  obtain ⟨εsmall₁, hεsmall₁, hsmall₁⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant₁ hconstant₁ 1 alpha₁ 0 halpha₁
  obtain ⟨εsmall₂, hεsmall₂, hsmall₂⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant₂ hconstant₂ 1 alpha₂ 0 halpha₂
  obtain ⟨εdecay, hεdecay, hdecay⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      (ENNReal.ofReal (Real.exp 2)) ENNReal.ofReal_ne_top
      0 sourceRate targetRate hrate
  let ε₀ := min εsmall₁ (min εsmall₂ εdecay)
  have hε₀ : 0 < ε₀ := lt_min hεsmall₁ (lt_min hεsmall₂ hεdecay)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hle n hn
  let x₁ : ℝ≥0∞ := constant₁ * ENNReal.ofReal (ε ^ alpha₁)
  let x₂ : ℝ≥0∞ := constant₂ * ENNReal.ofReal (ε ^ alpha₂)
  have hx₁ : x₁ ≠ ⊤ := ENNReal.mul_ne_top hconstant₁ ENNReal.ofReal_ne_top
  have hx₂ : x₂ ≠ ⊤ := ENNReal.mul_ne_top hconstant₂ ENNReal.ofReal_ne_top
  have hx : x₁ + x₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx₁, hx₂⟩
  have hn_ennreal : (n : ℝ≥0∞) ≤ ENNReal.ofReal |Real.log ε| := by
    simpa using ENNReal.ofReal_le_ofReal hn
  have hlog_one :
      ENNReal.ofReal (|Real.log ε| ^ (1 : ℝ)) =
        ENNReal.ofReal |Real.log ε| := by simp
  have hn₁ : (n : ℝ≥0∞) * x₁ ≤ 1 := by
    calc
      (n : ℝ≥0∞) * x₁ ≤ ENNReal.ofReal |Real.log ε| * x₁ := by gcongr
      _ = constant₁ * ENNReal.ofReal (|Real.log ε| ^ (1 : ℝ)) *
          ENNReal.ofReal (ε ^ alpha₁) := by
        simp only [x₁, hlog_one]
        ac_rfl
      _ ≤ 1 := by
        simpa using hsmall₁ ε hε (hle.trans (min_le_left _ _))
  have hn₂ : (n : ℝ≥0∞) * x₂ ≤ 1 := by
    calc
      (n : ℝ≥0∞) * x₂ ≤ ENNReal.ofReal |Real.log ε| * x₂ := by gcongr
      _ = constant₂ * ENNReal.ofReal (|Real.log ε| ^ (1 : ℝ)) *
          ENNReal.ofReal (ε ^ alpha₂) := by
        simp only [x₂, hlog_one]
        ac_rfl
      _ ≤ 1 := by
        simpa using hsmall₂ ε hε
          (hle.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
  have hnx : (n : ℝ≥0∞) * (x₁ + x₂) ≤ 2 := by
    rw [mul_add]
    exact (add_le_add hn₁ hn₂).trans_eq (by norm_num)
  have hmass := one_add_pow_le_exp_two_of_nat_mul_le_two hx n hnx
  calc
    ENNReal.ofReal (ε ^ sourceRate) *
          (1 + constant₁ * ENNReal.ofReal (ε ^ alpha₁) +
            constant₂ * ENNReal.ofReal (ε ^ alpha₂)) ^ n =
        ENNReal.ofReal (ε ^ sourceRate) * (1 + (x₁ + x₂)) ^ n := by
      simp only [x₁, x₂]
      congr 2
      ac_rfl
    _ ≤ ENNReal.ofReal (ε ^ sourceRate) *
        ENNReal.ofReal (Real.exp 2) := by gcongr
    _ = ENNReal.ofReal (Real.exp 2) *
          ENNReal.ofReal (|Real.log ε| ^ (0 : ℝ)) *
          ENNReal.ofReal (ε ^ sourceRate) := by simp [mul_comm]
    _ ≤ ENNReal.ofReal (ε ^ targetRate) :=
      hdecay ε hε
        (hle.trans (min_le_right _ _ |>.trans (min_le_right _ _)))

private def commonStepFourGaussianConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (9 * beta / 20) d

private theorem commonFinalMassBound_eq_terminalFormula
    (ctx : MainEstimateCommonContext d) :
    commonFinalMassBound ctx =
      1 + commonStepFourGaussianConstant d ctx.beta *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (9 / 10 * paperThetaZero d)) := by
  unfold commonFinalMassBound commonFinalOneParticleGap
    commonStepFourGaussianConstant
  rw [show ctx.weight ctx.layerCount = 9 * ctx.beta / 20 by
      exact layerBeta_last ctx.layerCount ctx.beta,
    show ctx.exponent ctx.layerCount = 9 / 10 * paperThetaZero d by
      exact layerTheta_last ctx.layerCount d]
  ac_rfl

/-- Consume an exact scalar two-gap comparison using the common terminal mass
formula.  This does not assert the scalar premise. -/
theorem commonFinalLayerStepFourTerminalBinomial_le_of_logCapScalar
    {ctx : MainEstimateCommonContext d} {targetRate : ℝ}
    (hscalar :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (1 +
            (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
              gaussianMass (9 * ctx.beta / 20) d) *
              ENNReal.ofReal
                (ctx.parameters.epsilon ^
                  (9 / 10 * paperThetaZero d)) +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate)) :
    ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
      (commonFinalMassBound ctx +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
        ctx.parameters.A ctx.layerCount ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  rw [commonFinalMassBound_eq_terminalFormula]
  exact hscalar

/-- Fixed dimension, positive Maxwellian weight, positive `Cstar 14`, and a
target rate below the equation-(6.3) base exponent determine one threshold
before the arbitrary common context and its epsilon vary. -/
theorem exists_pos_commonFinalLayerStepFourTerminalBinomial_le_epsilonPower
    (d : ℕ) (beta Cstar14 targetRate : ℝ)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrate : targetRate < mainEstimateBaseExponent d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d, ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 → ctx.parameters.epsilon ≤ ε₀ →
          ENNReal.ofReal
              (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
            (commonFinalMassBound ctx +
                ENNReal.ofReal
                  (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
              ctx.parameters.A ctx.layerCount ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := commonStepFourGaussianConstant d beta
  have hterminalWeight : 0 < 9 * beta / 20 := by nlinarith
  have hconstant : constant ≠ ⊤ := by
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (gaussianMass_ne_top hterminalWeight d)
  have halpha : 0 < 9 / 10 * paperThetaZero d :=
    mul_pos (by norm_num) (paperThetaZero_pos d)
  have hgain : 0 < Cstar14⁻¹ := inv_pos.mpr hCstar14
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_logCap_twoGapBinomial_le_epsilonPower
      constant 1 hconstant ENNReal.one_ne_top halpha hgain hrate
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxBeta hctxCstar hε₀
  apply commonFinalLayerStepFourTerminalBinomial_le_of_logCapScalar
  have hcap :
      (ctx.parameters.A ctx.layerCount : ℝ) ≤
        |Real.log ctx.parameters.epsilon| :=
    ctx.parameters.A_terminal_cast_le_log
  have hbound := hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀
    (ctx.parameters.A ctx.layerCount) hcap
  simpa [constant, commonStepFourGaussianConstant, hctxBeta, hctxCstar]
    using hbound

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_logCap_twoGapBinomial_le_epsilonPower
#print axioms Boltzmann.Estimates.commonFinalLayerStepFourTerminalBinomial_le_of_logCapScalar
#print axioms Boltzmann.Estimates.exists_pos_commonFinalLayerStepFourTerminalBinomial_le_epsilonPower
