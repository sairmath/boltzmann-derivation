module

public import Boltzmann.Estimates.PageSixtyTwo

/-!
# The page-62 Step-2 scalar rate boundary

Printed page 62 iterates equation (3.19), substitutes equation (6.4), and then
declares the resulting finite layer sum negligible using the qualitative
parameter hierarchy (1.33).  The paper does not print the quantitative
`tau`--`epsilon` threshold needed to turn that declaration into a specified
power of `epsilon`.  This module therefore exposes that missing comparison as
an explicit scalar boundary; it does not construct a threshold.

The budget below is the one already proved from the source equations.  Its
outer carrier is `Finset.Icc 1 ell`, because Proposition 3.25(3) gives
`Err(0) = 0`, rather than the `ell = 0` shorthand term printed on page 62.
Every amplification product uses `layerFactor`, which retains the factor `2`
from equation (3.19); the page-62 shorthand display omits that factor.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The exact `k`-summand in the proved equation-(3.19) layer iteration. -/
def stepTwoLayerSummand (ctx : MainEstimateContext d) (ell k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
      (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
        ((ctx.parameters.Lambda k : ℝ) / 10)) *
    ∏ j ∈ Finset.Icc (k + 1) ell, layerFactor ctx j

/-- The exact proved Step-2 budget, indexed by the positive layers. -/
def stepTwoLayerBudget (ctx : MainEstimateContext d) (ell : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 ell, stepTwoLayerSummand ctx ell k

/-- The single scalar closure boundary for the Step-2 budget at exponent
`rho`.  This is the quantitative comparison left implicit by the paper's
notation `\ll 1`. -/
def StepTwoClosureAtRate (ctx : MainEstimateContext d) (ell : ℕ)
    (rho : ℝ) : Prop :=
  stepTwoLayerBudget ctx ell ≤
    ENNReal.ofReal (ctx.parameters.epsilon ^ rho)

/-- A sufficient pointwise threshold, dividing the target equally among the
exactly `ell` indices in `Finset.Icc 1 ell`. -/
def StepTwoPointwiseThresholdAtRate (ctx : MainEstimateContext d) (ell : ℕ)
    (rho : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 ell,
    stepTwoLayerSummand ctx ell k ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) / (ell : ℝ≥0∞)

/-- The pointwise scalar threshold closes the complete finite Step-2 budget. -/
theorem stepTwoClosureAtRate_of_pointwiseThreshold
    {ctx : MainEstimateContext d} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hthreshold : StepTwoPointwiseThresholdAtRate ctx ell rho) :
    StepTwoClosureAtRate ctx ell rho := by
  unfold StepTwoClosureAtRate stepTwoLayerBudget
  calc
    (∑ k ∈ Finset.Icc 1 ell, stepTwoLayerSummand ctx ell k) ≤
        ∑ _k ∈ Finset.Icc 1 ell,
          ENNReal.ofReal (ctx.parameters.epsilon ^ rho) / (ell : ℝ≥0∞) :=
      Finset.sum_le_sum hthreshold
    _ = (ell : ℝ≥0∞) *
          (ENNReal.ofReal (ctx.parameters.epsilon ^ rho) / (ell : ℝ≥0∞)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]
    _ = ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := by
      exact ENNReal.mul_div_cancel
        (by exact_mod_cast (Nat.ne_of_gt hell)) (ENNReal.natCast_ne_top ell)

/-- The source-exact layer iteration reaches the requested epsilon power once
the missing scalar closure boundary is supplied. -/
theorem layerErrorNorm_le_epsilonPower_of_stepTwoClosure
    {ctx : MainEstimateContext d} {s ell : ℕ}
    (hmeas : ∀ m : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime m) z|) volume)
    (h318 : Proposition325Equation318 ctx.data ctx.classes ctx.integrals)
    (h319 : Proposition325Equation319 ctx.data)
    (h61 : Proposition61Bounds ctx) (h62 : Proposition62Bounds ctx)
    (hs1 : 1 ≤ s)
    (hsA : ∀ m : ℕ, m ≤ ctx.layerCount → s ≤ ctx.parameters.A m)
    (hs0 : s ≤ ctx.parameters.A 0)
    (hell : ell ≤ ctx.layerCount) {rho : ℝ}
    (hclose : StepTwoClosureAtRate ctx ell rho) :
    layerErrorNorm ctx s ell ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := by
  exact (layerErrorNorm_le_sum_tau hmeas h318 h319 h61 h62 hs1 hsA hs0
    hell).trans hclose

/-- A uniform summand bound and one finite-cardinality absorption inequality
are sufficient for the scalar closure boundary. -/
theorem stepTwoLayerBudget_le_epsilonPower_of_uniform
    {ctx : MainEstimateContext d} {ell : ℕ} {B : ℝ≥0∞} {rho : ℝ}
    (hterm : ∀ k ∈ Finset.Icc 1 ell,
      stepTwoLayerSummand ctx ell k ≤ B)
    (habsorb : (ell : ℝ≥0∞) * B ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    StepTwoClosureAtRate ctx ell rho := by
  unfold StepTwoClosureAtRate stepTwoLayerBudget
  calc
    (∑ k ∈ Finset.Icc 1 ell, stepTwoLayerSummand ctx ell k) ≤
        ∑ _k ∈ Finset.Icc 1 ell, B :=
      Finset.sum_le_sum hterm
    _ = (ell : ℝ≥0∞) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]
    _ ≤ ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := habsorb

end

end Boltzmann.Estimates
