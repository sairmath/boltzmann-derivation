import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate

/-!
# Small-epsilon absorption for the page-62 Step-3 tensor factor

The Step-3 budget contains a particle factor, a one-particle gap, and the
power of the corresponding mass bound.  Under the terminal logarithmic
particle cap, the product of the particle factor and the gap is eventually at
most one.  The mass-bound power is then at most `exp 1`, while a second
logarithmic-power estimate absorbs the remaining factors into any strictly
weaker epsilon power.

The scalar constant and both rates are fixed before epsilon varies.  The
paper-facing endpoint also fixes the dimension and positive Maxwellian weight
before choosing the threshold.  These results do not select the Step-3 target
rate, prove its gap above the final paper exponent, construct the Step-2 or
Step-4 gates, or combine the scalar thresholds into the uniform `epsilon_0`
required by Theorem 1.
-/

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

private def finalStepThreeConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
              (volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
                gaussianMass (9 * ctx.beta / 20) d) *
              ENNReal.ofReal
                (ctx.parameters.epsilon ^
                  (9 / 10 * paperThetaZero d))) ^
            (ctx.parameters.A ctx.layerCount - 1) *
          ((volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
below the terminal exponent `9 * theta_0 / 10`, one positive threshold controls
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
