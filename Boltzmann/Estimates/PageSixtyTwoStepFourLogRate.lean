module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourLogRate
public import Boltzmann.Estimates.PageSixtyTwoTerminalRate
public import Boltzmann.Molecule.CumulantFormula

/-!
# Legacy page-62 Step-4 endpoint after common scalar-owner migration

## Source map and preserved API

Definition 1.6 and equations (1.32) and (1.34) on printed page 14 supply the
natural terminal cap and layer sequences.  Proposition 6.2, equation (6.3),
on printed page 61 is the upstream source of the exponent
`mainEstimateBaseExponent d = 3 ^ (-(d + 2))` and the `(Cstar 14)⁻¹`
gain.  Step 4 on printed page 62 supplies the exact binomial term retained by
the existing endpoints.  This module does not prove Proposition 6.2.

The legacy Gaussian constant, terminal-mass formula, and two public theorem
declarations and bodies remain byte-identical.  The context-free two-gap
absorber keeps its existing fully qualified name and now belongs uniquely to
`PageSixtyTwoCommonStepFourLogRate`; this module imports that owner.

The quantified positive-epsilon threshold is a Lean-derived consequence of
the page-62 Step-4 absorption argument and is not stated verbatim in the
paper.  The supplied parameters retain the full `A_terminal_spec`, while
the endpoint uses only `A_terminal_cast_le_log`,
`(A_L : Real) <= |log epsilon|`; it uses neither the strict successor
direction nor equality with the real logarithm.  The exact
`mainEstimateBaseExponent`, `Cstar 14` inverse, `finalMassBound`,
terminal `9 * beta / 20` weight, and `9 / 10 * paperThetaZero d` exponent
are unchanged.  Context beta and `Cstar 14` are tied to the fixed values by
explicit equalities, and the target rate remains strictly below the source
rate.  The statements are all-dimensional.

The six lexical imports name direct owners.  No common context is extended to
a legacy context, no reverse representation map is supplied, and no
aggregate inequality is inverted.  This module constructs no hierarchy, rate
allocation, combined threshold, Formulae package, high-dimensional remainder
estimate, Proposition 5.18 result, uniform-time statement, or Theorem 1
conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private def stepFourGaussianConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (9 * beta / 20) d

private theorem finalMassBound_eq_terminalFormula
    (ctx : MainEstimateContext d) :
    finalMassBound ctx =
      1 + stepFourGaussianConstant d ctx.beta *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (9 / 10 * paperThetaZero d)) := by
  unfold finalMassBound finalOneParticleGap stepFourGaussianConstant
  rw [show ctx.weight ctx.layerCount = 9 * ctx.beta / 20 by
      exact layerBeta_last ctx.layerCount ctx.beta,
    show ctx.exponent ctx.layerCount = 9 / 10 * paperThetaZero d by
      exact layerTheta_last ctx.layerCount d]
  ac_rfl

/-- Consume the scalar two-gap binomial estimate using the exact terminal
Gaussian, terminal exponent, and common mass bound.  This is a representation
bridge and does not assert that its scalar premise holds. -/
theorem finalLayerStepFourTerminalBinomial_le_of_logCapScalar
    {ctx : MainEstimateContext d} {targetRate : ℝ}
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
      (finalMassBound ctx +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
        ctx.parameters.A ctx.layerCount ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  rw [finalMassBound_eq_terminalFormula]
  exact hscalar

/-- For fixed dimension, positive Maxwellian weight, positive `Cstar 14`, and
target rate below the Step-4 source exponent, one positive threshold controls
the exact terminal Step-4 binomial gate for every compatible context below
that threshold.  The threshold therefore precedes the varying context and its
epsilon. -/
theorem exists_pos_finalLayerStepFourTerminalBinomial_le_epsilonPower
    (d : ℕ) (beta Cstar14 targetRate : ℝ)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrate : targetRate < mainEstimateBaseExponent d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d, ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 → ctx.parameters.epsilon ≤ ε₀ →
          ENNReal.ofReal
              (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
            (finalMassBound ctx +
                ENNReal.ofReal
                  (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
              ctx.parameters.A ctx.layerCount ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := stepFourGaussianConstant d beta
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
  apply finalLayerStepFourTerminalBinomial_le_of_logCapScalar
  have hcap :
      (ctx.parameters.A ctx.layerCount : ℝ) ≤
        |Real.log ctx.parameters.epsilon| :=
    ctx.parameters.A_terminal_cast_le_log
  have hbound := hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀
    (ctx.parameters.A ctx.layerCount) hcap
  simpa [constant, stepFourGaussianConstant, hctxBeta, hctxCstar] using hbound

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.finalLayerStepFourTerminalBinomial_le_of_logCapScalar
#print axioms Boltzmann.Estimates.exists_pos_finalLayerStepFourTerminalBinomial_le_epsilonPower
