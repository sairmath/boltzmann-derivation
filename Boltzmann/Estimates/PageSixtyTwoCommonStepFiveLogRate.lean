module

public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Estimates.TwoParticle
public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-neutral page-62 Step-5 logarithmic threshold

## Source map and exact dependencies

Definition 1.6 and equation (1.32) on printed page 14 fix the natural terminal
cap.  Theorem 1 supplies the Maxwellian weight and amplitude used in the
final excluded-overlap estimate.  Step 5 on printed page 62 bounds that
term by a fixed dimensional and Maxwellian constant times
`s^2 * epsilon^d`, then uses `s <= |log epsilon|` to absorb the squared
logarithm into a weaker epsilon power.

The terminal budget below is the committed common quantity.  It preserves
`ENNReal.ofReal A`, `(pi / (2 * beta))^(d / 2)`, `epsilon^d`, and the exact
Euclidean ball-volume constant.  The supplied parameter record retains the
full `A_terminal_spec`.  The terminal-budget consumer specifically uses only
`A_terminal_cast_le_log`, the exact comparison
`(A_L : Real) <= |log epsilon|`; it neither identifies the natural cap with
a real number nor invokes the strict successor inequality.

The scalar absorber is independent of either context representation.  Its
existing fully qualified name and signature move here unchanged, so all
legacy consumers continue to see the same theorem through the migrated
legacy module.  The two new endpoint theorems quantify over arbitrary
supplied `MainEstimateCommonContext` values and import no legacy rate module.
They are valid in every natural dimension under the displayed strict rate
gap.  The Maxwellian amplitude remains under `ENNReal.ofReal`, so no sign
premise on it is introduced.  Positivity of the theorem weight is retained
even though the finite-constant scalar proof itself needs only the rate gap.

## Representation boundary and nonclaims

This module constructs no context, hierarchy, allocation, combined
threshold, legacy enumeration, reverse representation map, Formulae package,
high-dimensional remainder estimate, Proposition 5.18 result, uniform-time
statement, or Theorem 1 conclusion.  It derives no termwise fact from an
aggregate inequality.  Its five lexical imports are the direct owners of the
common Step-5 budget, common context, layer projections, Euclidean ball
constant, and exact terminal-cap bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Set Topology
open scoped ENNReal

noncomputable section

private theorem exists_pos_real_const_mul_absLog_rpow_mul_rpow_le_rpow
    (constant logPower sourceRate targetRate : ℝ)
    (hrate : targetRate < sourceRate) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      constant * |Real.log ε| ^ logPower * ε ^ sourceRate ≤
        ε ^ targetRate := by
  let gap : ℝ := sourceRate - targetRate
  have hgap : 0 < gap := sub_pos.mpr hrate
  have hquotient :
      Tendsto (fun ε : ℝ ↦ |Real.log ε| ^ logPower / ε ^ (-gap))
        (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero logPower
      (neg_lt_zero.mpr hgap)).tendsto_div_nhds_zero
  have hproduct :
      Tendsto (fun ε : ℝ ↦ |Real.log ε| ^ logPower * ε ^ gap)
        (𝓝[>] 0) (𝓝 0) := by
    apply hquotient.congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    rw [Real.rpow_neg hε.out.le, div_inv_eq_mul]
  have hscaled :
      Tendsto
        (fun ε : ℝ ↦ constant * (|Real.log ε| ^ logPower * ε ^ gap))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hproduct
  have hnear :
      {ε : ℝ |
          constant * (|Real.log ε| ^ logPower * ε ^ gap) < 1} ∈
        𝓝[>] 0 :=
    hscaled.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro ε hε hε₀
  have hεball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    linarith
  have hsmall :
      constant * (|Real.log ε| ^ logPower * ε ^ gap) < 1 :=
    hball ⟨hεball, hε⟩
  calc
    constant * |Real.log ε| ^ logPower * ε ^ sourceRate =
        ε ^ targetRate *
          (constant * (|Real.log ε| ^ logPower * ε ^ gap)) := by
      rw [show sourceRate = targetRate + gap by simp [gap], Real.rpow_add hε]
      ring
    _ ≤ ε ^ targetRate * 1 :=
      mul_le_mul_of_nonneg_left hsmall.le
        (Real.rpow_nonneg hε.le targetRate)
    _ = ε ^ targetRate := mul_one _

/-- A fixed finite ENNReal constant and fixed logarithmic power are absorbed
by every strictly weaker epsilon power below one positive threshold. -/
theorem exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
    (constant : ℝ≥0∞) (hconstant : constant ≠ ⊤)
    (logPower sourceRate targetRate : ℝ)
    (hrate : targetRate < sourceRate) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      constant * ENNReal.ofReal (|Real.log ε| ^ logPower) *
          ENNReal.ofReal (ε ^ sourceRate) ≤
        ENNReal.ofReal (ε ^ targetRate) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_real_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant.toReal logPower sourceRate targetRate hrate
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀
  rw [← ENNReal.ofReal_toReal hconstant,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul
      (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (abs_nonneg _) logPower))]
  exact ENNReal.ofReal_le_ofReal (hall ε hε hε₀)

private theorem exists_pos_commonFinalStepFiveScalar_le_epsilonPower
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

/-- Consume an exact scalar logarithmic comparison at the natural terminal cap
to obtain the named common Step-5 budget bound. -/
theorem commonFinalStepFiveBudget_terminal_le_of_logPowerScalar
    {d : ℕ} {ctx : MainEstimateCommonContext d} {A targetRate : ℝ}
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
    commonFinalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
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
    commonFinalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A =
        ((ENNReal.ofReal A *
              ENNReal.ofReal
                ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
            euclideanBallVolumeConstant d) *
          (ctx.parameters.A ctx.layerCount : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ctx.parameters.epsilon ^ d := by
      unfold commonFinalStepFiveBudget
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

/-- Fixed dimension, positive Maxwellian weight, amplitude, and a target rate
strictly below the dimensional source power determine one positive threshold
before the common context and its epsilon vary. -/
theorem exists_pos_commonFinalStepFiveBudget_terminal_le_epsilonPower
    (d : ℕ) (beta A targetRate : ℝ)
    (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d, ctx.beta = beta →
        ctx.parameters.epsilon ≤ ε₀ →
          commonFinalStepFiveBudget ctx
              (ctx.parameters.A ctx.layerCount) A ≤
            ENNReal.ofReal (ctx.parameters.epsilon ^ targetRate) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonFinalStepFiveScalar_le_epsilonPower
      d beta A targetRate hrate
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxBeta hε₀
  have _hctxBeta : 0 < ctx.beta := hctxBeta.symm ▸ hbeta
  apply commonFinalStepFiveBudget_terminal_le_of_logPowerScalar
  rw [hctxBeta]
  exact hall ctx.parameters.epsilon
    ctx.parameters.epsilon_positive hε₀

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
#print axioms Boltzmann.Estimates.commonFinalStepFiveBudget_terminal_le_of_logPowerScalar
#print axioms Boltzmann.Estimates.exists_pos_commonFinalStepFiveBudget_terminal_le_epsilonPower
