import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate
import Boltzmann.Estimates.PageSixtyTwoStepFourRate

/-!
# Small-epsilon absorption for the page-62 Step-4 binomial factor

The exact Step-4 combinatorial reduction leaves a source epsilon power times
a binomial power.  At the terminal particle cap its base is
`1 + K epsilon^(9 theta_0 / 10) + epsilon^(Cstar 14)⁻¹`.  When the Maxwellian
constant and `Cstar 14` are fixed before epsilon varies, the logarithmic cap
makes the two nonconstant contributions uniformly small.  The binomial power
is then bounded by `exp 2`, and the source epsilon power absorbs this remaining
constant at every strictly weaker target rate.

The final endpoint fixes the dimension, positive Maxwellian weight, positive
`Cstar 14`, and target rate before choosing the threshold.  It does not choose
those parameters from the qualitative hierarchy, construct the Step-2 gate,
combine the separate thresholds, or produce the uniform context family of
Theorem 1.
-/

namespace Boltzmann.Estimates

open Filter Set Topology MeasureTheory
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

private def stepFourGaussianConstant (d : ℕ) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
            (volume (Metric.closedBall (0 : Boltzmann.Position d) 1) *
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
