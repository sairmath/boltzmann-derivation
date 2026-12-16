module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwo

/-!
# The page-62 terminal Step-3 and Step-5 rate boundaries

This module names exactly the Step-3 tensor budget and the Step-5
excluded-overlap budget occurring in the explicit page-62 assembly.  It proves
their monotonicity up to the terminal particle cap and propagates a stated
terminal scalar threshold to every `s <= A_L`.

The paper does not print the quantitative small-parameter thresholds needed to
bound these explicit terms by a specified power of `epsilon`.  Accordingly,
this module exposes those terminal comparisons as hypotheses; it does not
construct them from the qualitative parameter hierarchy.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact terminal one-particle gap used in page-62 Step 3. -/
def finalOneParticleGap (ctx : MainEstimateContext d) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
    (gaussianMass (ctx.weight ctx.layerCount) d *
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ ctx.exponent ctx.layerCount))

/-- The exact common mass bound used in page-62 Steps 3 and 4. -/
def finalMassBound (ctx : MainEstimateContext d) : ℝ≥0∞ :=
  1 + finalOneParticleGap ctx

/-- The exact Step-3 tensor-difference contribution to the final-layer
explicit budget. -/
def finalStepThreeBudget (ctx : MainEstimateContext d) (s : ℕ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) * finalMassBound ctx ^ (s - 1) * finalOneParticleGap ctx

/-- The exact Step-5 excluded-overlap contribution, including all dimensional
and Maxwellian constants. -/
def finalStepFiveBudget (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) ^ 2 *
    ((ENNReal.ofReal A *
        ENNReal.ofReal
          ((Real.pi / (2 * ctx.beta)) ^ ((d : ℝ) / 2))) *
      ((ENNReal.ofReal ctx.parameters.epsilon) ^ d *
        euclideanBallVolumeConstant d))

/-- The terminal-cap instance is the largest Step-3 budget throughout the
paper range `s <= A_L`. -/
theorem finalStepThreeBudget_mono_to_terminal
    {ctx : MainEstimateContext d} {s : ℕ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount) :
    finalStepThreeBudget ctx s ≤
      finalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) := by
  unfold finalStepThreeBudget
  have hmass : 1 ≤ finalMassBound ctx := by
    unfold finalMassBound
    exact le_add_right le_rfl
  have hsub : s - 1 ≤ ctx.parameters.A ctx.layerCount - 1 :=
    Nat.sub_le_sub_right hs 1
  gcongr

/-- The terminal-cap instance is the largest Step-5 budget throughout the
paper range `s <= A_L`. -/
theorem finalStepFiveBudget_mono_to_terminal
    {ctx : MainEstimateContext d} {s : ℕ} {A : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount) :
    finalStepFiveBudget ctx s A ≤
      finalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A := by
  unfold finalStepFiveBudget
  gcongr

/-- A stated terminal Step-3 threshold gives the same requested rate uniformly
throughout the paper particle range. -/
theorem finalStepThreeBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateContext d} {s : ℕ} {rho : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount)
    (hthreshold :
      finalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    finalStepThreeBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) :=
  (finalStepThreeBudget_mono_to_terminal hs).trans hthreshold

/-- A stated terminal Step-5 threshold gives the same requested rate uniformly
throughout the paper particle range. -/
theorem finalStepFiveBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateContext d} {s : ℕ} {A rho : ℝ}
    (hs : s ≤ ctx.parameters.A ctx.layerCount)
    (hthreshold :
      finalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    finalStepFiveBudget ctx s A ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) :=
  (finalStepFiveBudget_mono_to_terminal hs).trans hthreshold

end

end Boltzmann.Estimates
