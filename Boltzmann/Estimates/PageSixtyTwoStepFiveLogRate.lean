import Boltzmann.Estimates.PageSixtyTwoTerminalRate

/-!
# Small-epsilon absorption for the page-62 Step-5 logarithmic factor

This module separates a scalar threshold, whose constant and rates are fixed
before epsilon varies, from the consumer for a fixed page-62 context.  It
closes the exact logarithmic-power mechanism in Step 5 without manufacturing
the qualitative parameter hierarchy.

The results do not choose the Step-5 target rate, prove that it is stronger
than the final paper exponent, construct the Step-2--4 scalar gates, or combine
their thresholds into the global `epsilon_0` required by Theorem 1.
-/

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

/-- A fixed finite ENNReal constant and a fixed logarithmic power are absorbed
by any strictly weaker epsilon power below one positive threshold.  The
constant and all three exponents are quantified before the varying epsilon. -/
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

/-- The exact dimensional and Maxwellian constant in page-62 Step 5, followed
by the squared logarithmic cap, is absorbed by every rate strictly below the
dimensional epsilon power.  The fixed data `d`, `beta`, `A`, and `targetRate`
all precede the varying epsilon. -/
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
terminal Step-5 budget for every compatible context below that threshold.  In
particular, the threshold is chosen before the context's epsilon varies. -/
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
