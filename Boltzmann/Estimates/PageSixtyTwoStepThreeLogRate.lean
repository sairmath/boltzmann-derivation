module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepThreeLogRate
public import Boltzmann.Estimates.PageSixtyTwoTerminalRate

/-!
# Legacy page-62 Step-3 logarithmic endpoint after scalar-owner migration

## Source map and preserved API

Definition 1.6, equations (1.32) and (1.34) on printed page 14 give the
natural terminal cap, terminal weight 9 * beta / 20, and terminal exponent
(9 / 10) * theta_0.  Proposition 6.1 on printed page 61 supplies the final
one-particle approximation gap, and Step 3 on printed page 62 uses the exact
tensor factor retained below.

The two legacy public endpoint signatures and proof bodies remain unchanged.
The representation-independent terminal tensor absorber keeps its existing
fully qualified name, signature, and proof body, but its unique declaration
now belongs to PageSixtyTwoCommonStepThreeLogRate.  This legacy module imports
that owner and uses the theorem in its uniform endpoint.

The quantified positive-epsilon threshold is a Lean-derived consequence of
the page-62 scalar absorption argument and is not stated verbatim in the
paper.  The parameter record retains the full A_terminal_spec, while the
endpoint uses only A_terminal_cast_le_log, namely
(A_L : Real) <= |log epsilon|.  It does not use the strict successor
direction or identify the natural cap with a real number.  No common context
is extended to a legacy context, no reverse map is used, and no aggregate
inequality is inverted.

The statements are all-dimensional: no lattice-cover hypothesis or upper
dimension bound is assumed.

This module constructs no parameter hierarchy, rate allocation, combined
threshold, Formulae package, high-dimensional remainder estimate,
Proposition 5.18 result, uniform-time statement, or Theorem 1 conclusion.
The projected production imports are PageSixtyTwoCommonStepThreeLogRate and
PageSixtyTwoTerminalRate, in that order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Set Topology MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private def finalStepThreeConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (9 * beta / 20) d

private theorem finalOneParticleGap_eq_terminalFormula
    (ctx : MainEstimateContext d) :
    finalOneParticleGap ctx =
      finalStepThreeConstant d ctx.beta *
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (9 / 10 * paperThetaZero d)) := by
  unfold finalOneParticleGap finalStepThreeConstant
  rw [show ctx.weight ctx.layerCount = 9 * ctx.beta / 20 by
      exact layerBeta_last ctx.layerCount ctx.beta,
    show ctx.exponent ctx.layerCount = 9 / 10 * paperThetaZero d by
      exact layerTheta_last ctx.layerCount d]
  ac_rfl

/-- Consume the scalar logarithmic-cap estimate with the exact terminal
Gaussian and exponent identities to obtain the named Step-3 budget bound.
This theorem is a representation bridge and does not assert that its scalar
premise holds. -/
theorem finalStepThreeBudget_terminal_le_of_logCapScalar
    {ctx : MainEstimateContext d} {targetRate : ℝ}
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
    finalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  rw [finalStepThreeBudget, finalMassBound,
    finalOneParticleGap_eq_terminalFormula]
  exact hscalar

/-- For fixed dimension, positive Maxwellian weight, and target rate strictly
below the terminal exponent 9 * theta_0 / 10, one positive threshold controls
the exact terminal Step-3 budget for every compatible context below that
threshold.  Thus the threshold is chosen before the context's epsilon varies. -/
theorem exists_pos_finalStepThreeBudget_terminal_le_epsilonPower
    (d : ℕ) (beta targetRate : ℝ) (hbeta : 0 < beta)
    (hrate : targetRate < 9 / 10 * paperThetaZero d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d, ctx.beta = beta →
        ctx.parameters.epsilon ≤ ε₀ →
          finalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := finalStepThreeConstant d beta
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
  apply finalStepThreeBudget_terminal_le_of_logCapScalar
  have hcap :
      (ctx.parameters.A ctx.layerCount : ℝ) ≤
        |Real.log ctx.parameters.epsilon| :=
    ctx.parameters.A_terminal_cast_le_log
  have hbound := hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀
    (ctx.parameters.A ctx.layerCount) hcap
  simpa [constant, finalStepThreeConstant, hctxBeta] using hbound

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.finalStepThreeBudget_terminal_le_of_logCapScalar
#print axioms Boltzmann.Estimates.exists_pos_finalStepThreeBudget_terminal_le_epsilonPower
