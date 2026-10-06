module

public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# The SAME approximation has the Section 9.2 Bol bound

At one actual layer, the paper's P6.1 remainder bound and the SAME
solution's standing density bound control the actual approximation in
Bol_(2 beta / 5). The original layer weight is at least 9 beta / 20,
and the actual positive exponent and 0 < epsilon < 1 bound the error by 1.

The signed Bol norm uses its original pointwise lattice-cell suprema.
No spatial covering, changed norm, density measurability, representative
replacement, hard velocity cutoff, or high-velocity-tail assertion is
used. Only P6.1 at the given layer is assumed. The optional standing-bound
consumer retains an explicit horizon and derives layer-time membership.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualApproximationBolBound

open Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

private theorem signed_bolNorm_add_le {d : ℕ}
    (beta : ℝ) (f g : Boltzmann.PhasePoint d → ℝ) :
    bolNormReal beta (fun z => f z + g z) ≤
      bolNormReal beta f + bolNormReal beta g := by
  have cell (k : Fin d → ℤ) :
      bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k ≤
        bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := by
    apply iSup_le
    intro z
    calc
      bolIntegrand beta (fun w => ENNReal.ofReal |f w + g w|) z.1 ≤
          maxwellianWeight beta z.1 *
            (ENNReal.ofReal |f z.1| + ENNReal.ofReal |g z.1|) := by
          unfold bolIntegrand
          apply mul_le_mul' le_rfl
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = bolIntegrand beta (fun w => ENNReal.ofReal |f w|) z.1 +
            bolIntegrand beta (fun w => ENNReal.ofReal |g w|) z.1 := by
          simp only [bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |f q|) w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              bolIntegrand beta (fun q => ENNReal.ofReal |g q|) w.1) z)
  unfold bolNormReal bolNorm
  calc
    (∑' k : Fin d → ℤ,
        bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k) ≤
        ∑' k : Fin d → ℤ,
          (bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
            bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k) :=
      ENNReal.tsum_le_tsum cell
    _ = (∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k) +
        ∑' k : Fin d → ℤ,
          bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := ENNReal.tsum_add

/-- The actual approximation at this layer has the original Bol_(2 beta/5)
bound. Its P6.1 hypothesis and solution bound refer to the SAME context and
time; extended solution values are handled by ofReal(toReal f) <= f. -/
theorem approximation_bolNorm_two_fifths_le
    {d : ℕ} (ctx : MainEstimateCommonContext d) (ell : ℕ)
    (layer : ell ≤ ctx.layerCount) (h61 : CommonProposition61At ctx ell)
    (B : ℝ)
    (solutionBound : BolNormBounded ctx.beta (ctx.solution (ctx.time ell)) B) :
    bolNormReal (2 * ctx.beta / 5) (ctx.data.fA (ctx.parameters.layerTime ell)) ≤
        ENNReal.ofReal B + ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) ∧
      ENNReal.ofReal B + ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) ≤
        ENNReal.ofReal B + 1 := by
  let beta0 := 2 * ctx.beta / 5
  have lower : 9 * ctx.beta / 20 ≤ ctx.weight ell := by
    have last := ctx.weight_anti layer
    have endpoint : ctx.weight ctx.layerCount = 9 * ctx.beta / 20 :=
      Boltzmann.layerBeta_last ctx.layerCount ctx.beta
    rwa [endpoint] at last
  have weightComparison : beta0 ≤ ctx.weight ell := by
    dsimp only [beta0]
    linarith [ctx.beta_positive]
  have solutionWeight : beta0 ≤ ctx.beta := by
    dsimp only [beta0]
    linarith [ctx.beta_positive]
  have realSolutionBound :
      bolNormReal beta0 (fun z => (ctx.solution (ctx.time ell) z).toReal) ≤
        ENNReal.ofReal B := by
    calc
      _ ≤ bolNorm beta0 (ctx.solution (ctx.time ell)) := by
        unfold bolNormReal
        apply bolNorm_mono
        intro z
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ ≤ bolNorm ctx.beta (ctx.solution (ctx.time ell)) :=
        bolNorm_mono_beta solutionWeight _
      _ ≤ ENNReal.ofReal B := solutionBound
  have remainderBound : bolNormReal beta0 (ctx.proposition61Remainder ell) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) :=
    (bolNorm_mono_beta weightComparison _).trans h61.2
  have decomposition : ctx.data.fA (ctx.parameters.layerTime ell) =
      fun z => (ctx.solution (ctx.time ell) z).toReal + ctx.proposition61Remainder ell z :=
    funext h61.1
  have approximationBound :
      bolNormReal beta0 (ctx.data.fA (ctx.parameters.layerTime ell)) ≤
        ENNReal.ofReal B + ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) := by
    rw [decomposition]
    exact (signed_bolNorm_add_le beta0 _ _).trans
      (add_le_add realSolutionBound remainderBound)
  have errorOne : ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one
      ctx.parameters.epsilon_positive.le ctx.parameters.epsilon_lt_one.le
      (ctx.exponent_pos layer).le)
  exact ⟨approximationBound, add_le_add le_rfl errorOne⟩

/-- Consume the actual standing bound up to a supplied horizon. The
context does not own a horizon: the explicit final-layer inequality below
is retained, while current-layer time membership is derived. -/
theorem approximation_bolNorm_two_fifths_le_of_standing
    {d : ℕ} (ctx : MainEstimateCommonContext d) (ell : ℕ)
    (layer : ell ≤ ctx.layerCount) (h61 : CommonProposition61At ctx ell)
    (B T : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta B T ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ T) :
    bolNormReal (2 * ctx.beta / 5) (ctx.data.fA (ctx.parameters.layerTime ell)) ≤
        ENNReal.ofReal B + ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) ∧
      ENNReal.ofReal B + ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell) ≤
        ENNReal.ofReal B + 1 := by
  have timeNonnegative : 0 ≤ ctx.time ell := (ctx.parameters.layerTime ell).property
  have timeLe : ctx.time ell ≤ ctx.time ctx.layerCount := by
    have nonnegativeTimes : (ell : ℝ≥0) * ctx.parameters.tau.1 ≤
        (ctx.layerCount : ℝ≥0) * ctx.parameters.tau.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast layer) (by positivity)
    dsimp only [MainEstimateCommonContext.time, Proposition325Parameters.layerTime]
    exact_mod_cast nonnegativeTimes
  exact approximation_bolNorm_two_fifths_le ctx ell layer h61 B
    (standing.density (ctx.time ell) ⟨timeNonnegative, timeLe.trans horizon⟩)

end

end Boltzmann.Estimates.ActualApproximationBolBound
