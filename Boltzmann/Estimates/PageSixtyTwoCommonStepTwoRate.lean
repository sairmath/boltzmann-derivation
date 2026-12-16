module

public import Boltzmann.Estimates.Proposition325CommonLayerErrorIteration
public import Boltzmann.Estimates.Proposition325CommonPageSixtyTwo
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-neutral page-62 Step-2 rate boundary

Equation (3.18) on printed page 34 supplies the zero-layer identity and error
split, equation (3.19) on the same page supplies the layer amplification, and
equation (6.4) in Proposition 6.2 on printed page 61 bounds the first error.
Step 2 on printed page 62 iterates those inputs and then calls the resulting
finite layer sum negligible without printing the quantitative
`tau`--`epsilon` threshold.  This module exposes that missing scalar comparison
on the original `Proposition325Parameters`; it does not construct it.
The common-context declarations retain their statements as compatibility
readers, without reconstructing a context or any error-family data.

The exact positive-layer carrier is `Finset.Icc 1 ell`, because the zero-layer
error is already zero.  Each `k`-summand contains exactly
`tau^(Lambda_k / 10)` and the future-layer product over
`Finset.Icc (k + 1) ell`.  Every product retains
the factor `2` in the equation-(3.19) exponent
`-2(d-1) Lambda_j^2 A_j`.  The shorthand on printed page 62 omits that factor;
no bridge to the stronger shorthand is asserted.

All declarations are meaningful in every dimension and introduce no lattice-
cover or upper-dimensional premise.  The pointwise and uniform hypotheses are
explicit sufficient conditions for the aggregate scalar closure; no theorem
infers either termwise condition from an aggregate identity.  The module
constructs no unprinted small-parameter threshold, legacy rate package,
complete Formulae representation, common-to-legacy or exact-to-legacy map,
enumeration extension, final five-term absorption, Proposition 5.18 result,
or Theorem 1 conclusion.

The five lexical imports name the direct owners of the common equation-(3.19)
iteration, neutral page-62 Step 2, common context, neutral estimate bundle,
and paper-configuration carriers used below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The original parameter-only `k`-summand, including the factor `2`
from equation (3.19) in every future-layer amplification. -/
def parameterStepTwoLayerSummand
    (d : ℕ) (parameters : Proposition325Parameters) (ell k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
      (((parameters.tau.1 : NNReal) : ℝ) ^
        ((parameters.Lambda k : ℝ) / 10)) *
    ∏ j ∈ Finset.Icc (k + 1) ell,
      ENNReal.ofReal (parameters.epsilon ^
        (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 * parameters.A j : ℕ) : ℤ)))

/-- The same finite positive-layer budget without a representation payload. -/
def parameterStepTwoLayerBudget
    (d : ℕ) (parameters : Proposition325Parameters) (ell : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 ell, parameterStepTwoLayerSummand d parameters ell k

/-- The original-parameter Step-2 scalar closure at exponent `rho`. -/
def ParameterStepTwoClosureAtRate
    (d : ℕ) (parameters : Proposition325Parameters) (ell : ℕ) (rho : ℝ) : Prop :=
  parameterStepTwoLayerBudget d parameters ell ≤
    ENNReal.ofReal (parameters.epsilon ^ rho)

/-- The per-layer scalar threshold on the same positive-layer carrier. -/
def ParameterStepTwoPointwiseThresholdAtRate
    (d : ℕ) (parameters : Proposition325Parameters) (ell : ℕ) (rho : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 ell,
    parameterStepTwoLayerSummand d parameters ell k ≤
      ENNReal.ofReal (parameters.epsilon ^ rho) / (ell : ℝ≥0∞)

/-- A pointwise threshold closes the full original-parameter finite sum. -/
theorem parameterStepTwoClosureAtRate_of_pointwiseThreshold
    {parameters : Proposition325Parameters} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hthreshold : ParameterStepTwoPointwiseThresholdAtRate d parameters ell rho) :
    ParameterStepTwoClosureAtRate d parameters ell rho := by
  unfold ParameterStepTwoClosureAtRate parameterStepTwoLayerBudget
  calc
    (∑ k ∈ Finset.Icc 1 ell, parameterStepTwoLayerSummand d parameters ell k) ≤
        ∑ _k ∈ Finset.Icc 1 ell,
          ENNReal.ofReal (parameters.epsilon ^ rho) / (ell : ℝ≥0∞) :=
      Finset.sum_le_sum hthreshold
    _ = (ell : ℝ≥0∞) *
          (ENNReal.ofReal (parameters.epsilon ^ rho) / (ell : ℝ≥0∞)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]
    _ = ENNReal.ofReal (parameters.epsilon ^ rho) := by
      exact ENNReal.mul_div_cancel
        (by exact_mod_cast (Nat.ne_of_gt hell)) (ENNReal.natCast_ne_top ell)

private theorem parameterStepTwoLayerBudget_le_epsilonPower_of_uniform
    {parameters : Proposition325Parameters} {ell : ℕ} {B : ℝ≥0∞} {rho : ℝ}
    (hterm : ∀ k ∈ Finset.Icc 1 ell,
      parameterStepTwoLayerSummand d parameters ell k ≤ B)
    (habsorb : (ell : ℝ≥0∞) * B ≤
      ENNReal.ofReal (parameters.epsilon ^ rho)) :
    ParameterStepTwoClosureAtRate d parameters ell rho := by
  unfold ParameterStepTwoClosureAtRate parameterStepTwoLayerBudget
  calc
    (∑ k ∈ Finset.Icc 1 ell, parameterStepTwoLayerSummand d parameters ell k) ≤
        ∑ _k ∈ Finset.Icc 1 ell, B :=
      Finset.sum_le_sum hterm
    _ = (ell : ℝ≥0∞) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc]
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ rho) := habsorb

/-- The exact common-context `k`-summand in the proved equation-(3.19)
iteration. -/
def commonStepTwoLayerSummand
    (ctx : MainEstimateCommonContext d) (ell k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
      (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
        ((ctx.parameters.Lambda k : ℝ) / 10)) *
    ∏ j ∈ Finset.Icc (k + 1) ell, commonLayerFactor ctx j

/-- The exact common-context Step-2 budget on positive layers. -/
def commonStepTwoLayerBudget
    (ctx : MainEstimateCommonContext d) (ell : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 ell, commonStepTwoLayerSummand ctx ell k

/-- The common Step-2 scalar closure at exponent `rho`. -/
def CommonStepTwoClosureAtRate
    (ctx : MainEstimateCommonContext d) (ell : ℕ) (rho : ℝ) : Prop :=
  commonStepTwoLayerBudget ctx ell ≤
    ENNReal.ofReal (ctx.parameters.epsilon ^ rho)

/-- A sufficient pointwise threshold on exactly the positive-layer carrier. -/
def CommonStepTwoPointwiseThresholdAtRate
    (ctx : MainEstimateCommonContext d) (ell : ℕ) (rho : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 ell,
    commonStepTwoLayerSummand ctx ell k ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) / (ell : ℝ≥0∞)

/-- A pointwise common threshold closes the full finite Step-2 sum. -/
theorem commonStepTwoClosureAtRate_of_pointwiseThreshold
    {ctx : MainEstimateCommonContext d} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hthreshold : CommonStepTwoPointwiseThresholdAtRate ctx ell rho) :
    CommonStepTwoClosureAtRate ctx ell rho := by
  exact parameterStepTwoClosureAtRate_of_pointwiseThreshold
    (d := d) (parameters := ctx.parameters) hell hthreshold

/-- A uniform common summand bound plus one explicit absorption inequality
closes the scalar Step-2 budget. -/
theorem commonStepTwoLayerBudget_le_epsilonPower_of_uniform
    {ctx : MainEstimateCommonContext d} {ell : ℕ} {B : ℝ≥0∞} {rho : ℝ}
    (hterm : ∀ k ∈ Finset.Icc 1 ell,
      commonStepTwoLayerSummand ctx ell k ≤ B)
    (habsorb : (ell : ℝ≥0∞) * B ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    CommonStepTwoClosureAtRate ctx ell rho := by
  exact parameterStepTwoLayerBudget_le_epsilonPower_of_uniform
    (d := d) (parameters := ctx.parameters) hterm habsorb

/-- The neutral Step-2 estimate reaches the requested power from the explicit
common scalar closure. -/
theorem RepresentationNeutralMainEstimates.layerErrorNorm_le_epsilonPower_of_commonStepTwoClosure
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) {s ell : ℕ}
    (hmeas : ∀ m : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime m) z|) volume)
    (hs1 : 1 ≤ s)
    (hsA : ∀ m : ℕ, m ≤ ctx.layerCount → s ≤ ctx.parameters.A m)
    (hs0 : s ≤ ctx.parameters.A 0)
    (hell : ell ≤ ctx.layerCount) {rho : ℝ}
    (hclose : CommonStepTwoClosureAtRate ctx ell rho) :
    commonLayerErrorNorm ctx s ell ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := by
  exact (estimates.stepTwo hmeas hs1 hsA hs0 hell).trans hclose

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonStepTwoLayerSummand
#print axioms Boltzmann.Estimates.commonStepTwoLayerBudget
#print axioms Boltzmann.Estimates.CommonStepTwoClosureAtRate
#print axioms Boltzmann.Estimates.CommonStepTwoPointwiseThresholdAtRate
#print axioms Boltzmann.Estimates.commonStepTwoClosureAtRate_of_pointwiseThreshold
#print axioms Boltzmann.Estimates.commonStepTwoLayerBudget_le_epsilonPower_of_uniform
#print axioms Boltzmann.Estimates.RepresentationNeutralMainEstimates.layerErrorNorm_le_epsilonPower_of_commonStepTwoClosure
