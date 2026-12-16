module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoTerminalRate

/-!
# Legacy page-62 Step-5 logarithmic endpoint after scalar-owner migration

## Source map and preserved API

Definition 1.6 and equation (1.32) on printed page 14 give the natural
terminal cap.  Theorem 1 on printed page 6 supplies the Maxwellian weight
and amplitude, and Step 5 on printed page 62 gives the exact
excluded-overlap term absorbed here.  The two legacy public endpoint
signatures remain word-for-word unchanged.

The threshold still fixes the dimension, positive Maxwellian weight,
amplitude, and target rate before a supplied legacy context and its epsilon
vary.  It preserves the natural terminal cap, `ENNReal.ofReal A`, the full
Gaussian and Euclidean-ball constants, and the dimensional epsilon power.
The terminal consumer uses exactly `A_terminal_cast_le_log`,
`(A_L : Real) <= |log epsilon|`, from the supplied full
`A_terminal_spec`; it does not use the strict successor direction or identify
the natural cap with a real number.

The representation-independent ENNReal logarithmic absorber keeps its
existing fully qualified name, signature, and proof body, but its unique
declaration now belongs to `PageSixtyTwoCommonStepFiveLogRate`.  This legacy
module imports that owner and uses the theorem in its one remaining private
scalar helper.  No common context is extended to a legacy context, no
representation bridge is used, and no aggregate inequality is inverted.

This module constructs no hierarchy, context family, allocation, combined
threshold, Formulae package, high-dimensional remainder estimate,
Proposition 5.18 result, uniform-time statement, or Theorem 1 conclusion.
Its two lexical imports directly own the moved scalar absorber and the
unchanged legacy Step-5 budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Set Topology
open scoped ENNReal

noncomputable section

private theorem exists_pos_finalStepFiveScalar_le_epsilonPower
    (d : ℕ) (beta A targetRate : ℝ)
    (hrate : targetRate < (d : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ((ENNReal.ofReal A *
            ENNReal.ofReal
              ((Real.pi / (2 * beta)) ^ ((d : ℝ) / 2))) *
          euclideanBallVolumeConstant d) *
          ENNReal.ofReal (|Real.log ε| ^ (2 : ℝ)) *
          ENNReal.ofReal (ε ^ (d : ℝ)) ≤
        ENNReal.ofReal (ε ^ targetRate) := by
  apply exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  · exact hrate

/-- Consume the exact scalar logarithmic bound using the paper's terminal-cap
semantics to obtain the named terminal Step-5 budget bound.  This is a
representation bridge; it does not assert that the scalar bound holds. -/
theorem finalStepFiveBudget_terminal_le_of_logPowerScalar
    {d : ℕ} {ctx : MainEstimateContext d} {A targetRate : ℝ}
    (hscalar :
      ((ENNReal.ofReal A *
            ENNReal.ofReal
              ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
          euclideanBallVolumeConstant d) *
          ENNReal.ofReal
            (|Real.log ctx.parameters.epsilon| ^ (2 : ℝ)) *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ (d : ℝ)) ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate)) :
    finalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  have hcapReal :
      (ctx.parameters.A ctx.layerCount : ℝ) ≤
        |Real.log ctx.parameters.epsilon| :=
    ctx.parameters.A_terminal_cast_le_log
  have hcap :
      (ctx.parameters.A ctx.layerCount : ℝ≥0∞) ≤
        ENNReal.ofReal |Real.log ctx.parameters.epsilon| := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcapReal
  have hlog :
      ENNReal.ofReal
          (|Real.log ctx.parameters.epsilon| ^ (2 : ℝ)) =
        ENNReal.ofReal |Real.log ctx.parameters.epsilon| ^ 2 := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    exact ENNReal.rpow_natCast _ 2
  have hepsilon :
      ENNReal.ofReal (ctx.parameters.epsilon ^ (d : ℝ)) =
        ENNReal.ofReal ctx.parameters.epsilon ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos ctx.parameters.epsilon_positive]
    exact ENNReal.rpow_natCast _ d
  calc
    finalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A =
        ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            euclideanBallVolumeConstant d) *
          (ctx.parameters.A ctx.layerCount : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ctx.parameters.epsilon ^ d := by
      unfold finalStepFiveBudget
      ac_rfl
    _ ≤ ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            euclideanBallVolumeConstant d) *
          ENNReal.ofReal |Real.log ctx.parameters.epsilon| ^ 2 *
          ENNReal.ofReal ctx.parameters.epsilon ^ d := by
      gcongr
    _ = ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            euclideanBallVolumeConstant d) *
          ENNReal.ofReal
            (|Real.log ctx.parameters.epsilon| ^ (2 : ℝ)) *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ (d : ℝ)) := by
      rw [hlog, hepsilon]
    _ ≤ ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := hscalar

/-- For fixed dimension, positive Maxwellian weight, amplitude, and target
rate below the dimensional power, one positive threshold controls the exact
terminal Step-5 budget for every compatible legacy context below it. -/
theorem exists_pos_finalStepFiveBudget_terminal_le_epsilonPower
    (d : ℕ) (beta A targetRate : ℝ)
    (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d, ctx.beta = beta →
        ctx.parameters.epsilon ≤ ε₀ →
          finalStepFiveBudget ctx
              (ctx.parameters.A ctx.layerCount) A ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_finalStepFiveScalar_le_epsilonPower
      d beta A targetRate hrate
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxBeta hε₀
  have _hctxBeta : 0 < ctx.beta := hctxBeta.symm ▸ hbeta
  apply finalStepFiveBudget_terminal_le_of_logPowerScalar
  rw [hctxBeta]
  exact hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.finalStepFiveBudget_terminal_le_of_logPowerScalar
#print axioms Boltzmann.Estimates.exists_pos_finalStepFiveBudget_terminal_le_epsilonPower
