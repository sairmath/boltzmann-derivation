module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianLogRangeThreshold

/-!
# Termwise integration of the canonical-`H0` `f^A(0)` cumulant majorant

## Source map

Proposition 3.25, equations (3.15)--(3.16) on printed page 34 supply the
layer-zero cumulant decomposition and identify `f^A(0)` with the normalized
initial one-particle density.  Proposition 5.18, equations (5.71)--(5.72) on
printed page 54 bound each initial cumulant by the `f^A(0)` tensor times a
sum of initial-link factors.  Equations (5.77)--(5.79) on printed page 55
motivate the literal retained carrier `H1`, certified Penrose output `F`,
and exact condition `h0Candidate F = H0`.  The local-mass integration and
finite summation in equations (5.81)--(5.82) on printed page 56 motivate the
termwise integration boundary exposed here.

The retained-branch integrand keeps the complementary `f^A(0)` tensor, the
literal tensor on `H0`, the converted complete molecule initial-link factor,
and the supplied configuration map.  It is an exact real branch; its
nonnegativity is derived only under equation (3.16).  A certificate supplies
almost-everywhere measurability of each retained configuration map and an
extended-integral bound for each retained branch.  The exact finite bound sum
keeps the nonempty-`H0` filter, every `H1`, every certified `F`, and the
literal `h0Candidate F = H0` test.

The first consumer derives the integral bound for the full nonempty-target
majorant solely by expanding it into those branches and interchanging finite
sums with the nonnegative integral.  The second consumer composes that result
with a separately supplied finite bound-sum power estimate.  Thus every
termwise fact remains explicit; no termwise estimate is inferred from an
aggregate identity.  Its exponent is an arbitrary real supplied by the
caller, and no positivity or decay is concluded.

## Scope boundary

This module does not construct a branch certificate or prove its finite
bound-sum estimate.  Although the carrier sum is finite, its ENNReal value may
be `top` because the supplied branch bounds may be `top`; only the second
consumer's explicit power premise excludes that case.  Almost-everywhere
measurability of each configuration map is a certificate field and is not
strengthened to pointwise measurability.

No representation, bottom-forest source family, local-mass estimate, or
combinatorial power bound is constructed.  The module proves neither equation
(5.71), equation (5.81), complete equation (5.82), Proposition 5.18, a
zero-time correlation bound, or an epsilon threshold or rate from the paper
data, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The exact real branch occurring after expanding the nonempty-`H0`
tensor-molecule majorant through its `H1`/certified-output finite sums.
Both tensor factors and the source configuration map are kept literal.  The
definition alone makes no positivity claim; nonnegativity is proved below
under equation (3.16), represented by `h316`. -/
noncomputable def equation579H0FAZeroRetainedBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s) : ℝ :=
  let term := equation579RetainedMoleculeTerm_of_bottomForestSource
    (sources H0 hH0 H1 F hretained)
  |oneParticleTensorComplement (data.fA 0) H0.1 z| *
    (equation579H0FAZeroRealTensor data H0
        (restrictPaperConfiguration H0 z) *
      initialLinkFactor term.moleculeWellFormed term.labels term.boundary
        parameters.epsilon (term.bridge.configurationMap z))

/-- The exact filtered branch, extended by zero off either the nonempty
target filter or the canonical `h0Candidate = H0` filter. -/
private noncomputable def equation579H0FAZeroFilteredBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (z : PaperConfiguration d s) : ℝ :=
  if hH0 : H0.1.Nonempty then
    if hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
      equation579H0FAZeroRetainedBranchIntegrand
        data sources H0 hH0 H1 F hretained z
    else 0
  else 0

/-- Explicit termwise integration data for every genuinely retained branch.
The configuration map is required almost-everywhere measurable; no such fact
is inferred from the algebraic source bridge. -/
structure Equation579RetainedBranchIntegralCertificate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s) where
  bound : (H0 H1 : PaperLabelSubset s) →
    {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)} → ℝ≥0∞
  configurationMap_aemeasurable :
    ∀ (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
      (H1 : PaperLabelSubset s)
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)})
      (hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0),
      AEMeasurable
        (equation579RetainedMoleculeTerm_of_bottomForestSource
          (sources H0 hH0 H1 F hretained)).bridge.configurationMap volume
  branch_lintegral_le :
    ∀ (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
      (H1 : PaperLabelSubset s)
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)})
      (hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0),
      (∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal
            (equation579H0FAZeroRetainedBranchIntegrand
              data sources H0 hH0 H1 F hretained z) ∂volume) ≤
        bound H0 H1 F

/-- The exact finite ENNReal sum of the supplied branch bounds, retaining the
nonempty target filter and the literal `h0Candidate = H0` test. -/
noncomputable def equation579RetainedBranchBoundSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources) :
    ℝ≥0∞ := by
  classical
  exact ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
      (fun H0 ↦ H0.1.Nonempty),
    ∑ H1 : PaperLabelSubset s,
      ∑ F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          certificate.bound H0 H1 F
        else 0

private theorem measurable_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals) :
    Measurable (data.fA 0) := by
  have heq : data.fA 0 = fun w ↦
      (data.initialOneParticleDensity w).toReal := by
    funext w
    exact (initialOneParticleDensity_toReal_eq_fA_zero h316 w).symm
  rw [heq]
  exact data.initialOneParticleDensity.measurable_toFun.ennreal_toReal

private theorem measurable_equation579H0FAZeroTensor_restrict
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hfA : Measurable (data.fA 0)) (H0 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579H0FAZeroRealTensor data H0
        (restrictPaperConfiguration H0 z)) := by
  classical
  unfold equation579H0FAZeroRealTensor
  apply Finset.measurable_prod
  intro label _
  exact hfA.comp ((measurable_pi_apply label).comp
    (measurable_restrictPaperConfiguration H0))

private theorem aemeasurable_retainedBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0) :
    AEMeasurable (equation579H0FAZeroRetainedBranchIntegrand
      data sources H0 hH0 H1 F hretained) volume := by
  let term := equation579RetainedMoleculeTerm_of_bottomForestSource
    (sources H0 hH0 H1 F hretained)
  unfold equation579H0FAZeroRetainedBranchIntegrand
  exact
    (measurable_oneParticleTensorComplement
      (measurable_fA_zero h316) H0.1).abs.aemeasurable.mul
      ((measurable_equation579H0FAZeroTensor_restrict
          (measurable_fA_zero h316) H0).aemeasurable.mul
        ((measurable_initialLinkFactor term.moleculeWellFormed term.labels
          term.boundary parameters.epsilon).comp_aemeasurable
            (certificate.configurationMap_aemeasurable
              H0 hH0 H1 F hretained)))

private theorem retainedBranchIntegrand_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0)
    (z : PaperConfiguration d s) :
    0 ≤ equation579H0FAZeroRetainedBranchIntegrand
      data sources H0 hH0 H1 F hretained z := by
  let term := equation579RetainedMoleculeTerm_of_bottomForestSource
    (sources H0 hH0 H1 F hretained)
  unfold equation579H0FAZeroRetainedBranchIntegrand
  apply mul_nonneg (abs_nonneg _)
  apply mul_nonneg
  · unfold equation579H0FAZeroRealTensor
    apply Finset.prod_nonneg
    intro label _
    rw [h316.1]
    exact data.initialOneParticleDensityReal_nonnegative _
  · exact (initialLinkFactor_pos term.moleculeWellFormed term.labels
      term.boundary parameters.epsilon_positive
        (term.bridge.configurationMap z)).le

private theorem aemeasurable_filteredBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    AEMeasurable (equation579H0FAZeroFilteredBranchIntegrand
      data sources H0 H1 F) volume := by
  by_cases hH0 : H0.1.Nonempty
  · by_cases hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
    · have heq :
          equation579H0FAZeroFilteredBranchIntegrand
              data sources H0 H1 F =
            equation579H0FAZeroRetainedBranchIntegrand
              data sources H0 hH0 H1 F hretained := by
        funext z
        simp [equation579H0FAZeroFilteredBranchIntegrand, hH0,
          hretained]
      rw [heq]
      exact aemeasurable_retainedBranchIntegrand
        h316 sources certificate H0 hH0 H1 F hretained
    · have heq :
          equation579H0FAZeroFilteredBranchIntegrand
              data sources H0 H1 F =
            fun _z : PaperConfiguration d s ↦ 0 := by
        funext z
        simp [equation579H0FAZeroFilteredBranchIntegrand, hH0,
          hretained]
      rw [heq]
      exact measurable_const.aemeasurable
  · have heq :
        equation579H0FAZeroFilteredBranchIntegrand
            data sources H0 H1 F =
          fun _z : PaperConfiguration d s ↦ 0 := by
      funext z
      simp [equation579H0FAZeroFilteredBranchIntegrand, hH0]
    rw [heq]
    exact measurable_const.aemeasurable

private theorem filteredBranchIntegrand_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (z : PaperConfiguration d s) :
    0 ≤ equation579H0FAZeroFilteredBranchIntegrand
      data sources H0 H1 F z := by
  by_cases hH0 : H0.1.Nonempty
  · by_cases hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
    · simp only [equation579H0FAZeroFilteredBranchIntegrand, hH0,
        dite_eq_left, hretained]
      exact retainedBranchIntegrand_nonnegative
        h316 sources H0 hH0 H1 F hretained z
    · simp [equation579H0FAZeroFilteredBranchIntegrand, hH0,
        hretained]
  · simp [equation579H0FAZeroFilteredBranchIntegrand, hH0]

private theorem layerZeroMajorant_eq_sum_filteredBranches
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (z : PaperConfiguration d s) :
    proposition518LayerZeroNonemptyCumulantMajorant data
        (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z =
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        ∑ H1 : PaperLabelSubset s,
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
            equation579H0FAZeroFilteredBranchIntegrand
              data sources H0 H1 F z := by
  classical
  unfold proposition518LayerZeroNonemptyCumulantMajorant
  apply Finset.sum_congr rfl
  intro H0 hH0mem
  have hH0 : H0.1.Nonempty := (Finset.mem_filter.mp hH0mem).2
  rw [equation579AllH0FAZeroCumulantMoleculeMajorant, dite_eq_left hH0]
  unfold equation579H0FAZeroCumulantMoleculeMajorant
    equation579H0RetainedMoleculeInitialLinkFactorSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
  · simp [hretained, equation579H0FAZeroFilteredBranchIntegrand,
      hH0, equation579H0FAZeroRetainedBranchIntegrand]
  · simp [hretained, equation579H0FAZeroFilteredBranchIntegrand,
      hH0]

private theorem ofReal_layerZeroMajorant_eq_sum_filteredBranches
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal
        (proposition518LayerZeroNonemptyCumulantMajorant data
          (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z) =
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        ∑ H1 : PaperLabelSubset s,
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)},
            ENNReal.ofReal
              (equation579H0FAZeroFilteredBranchIntegrand
                data sources H0 H1 F z) := by
  rw [layerZeroMajorant_eq_sum_filteredBranches]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro H0 hH0mem
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro H1 _
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro F _
      exact filteredBranchIntegrand_nonnegative
        h316 sources H0 H1 F z
    · intro H1 _
      exact Finset.sum_nonneg fun F _ ↦
        filteredBranchIntegrand_nonnegative
          h316 sources H0 H1 F z
  · intro H0 _
    exact Finset.sum_nonneg fun H1 _ ↦
      Finset.sum_nonneg fun F _ ↦
        filteredBranchIntegrand_nonnegative
          h316 sources H0 H1 F z

private theorem lintegral_filteredBranch_le_boundTerm
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {sources : Equation579NonemptyH0BottomForestSourceFamily d s}
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (equation579H0FAZeroFilteredBranchIntegrand
            data sources H0 H1 F z) ∂volume) ≤
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        certificate.bound H0 H1 F
      else 0 := by
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
  · rw [ite_eq_left hretained]
    have heq :
        equation579H0FAZeroFilteredBranchIntegrand
            data sources H0 H1 F =
          equation579H0FAZeroRetainedBranchIntegrand
            data sources H0 hH0 H1 F hretained := by
      funext z
      simp [equation579H0FAZeroFilteredBranchIntegrand, hH0,
        hretained]
    rw [heq]
    exact certificate.branch_lintegral_le H0 hH0 H1 F hretained
  · rw [ite_eq_right hretained]
    simp [equation579H0FAZeroFilteredBranchIntegrand, hH0,
      hretained]

/-- Exact finite-sum lifting of the supplied retained-branch integral
certificate.  No bound on the aggregate majorant is assumed. -/
theorem lintegral_layerZeroMajorant_le_retainedBranchBoundSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (equation579AllH0FAZeroCumulantMoleculeMajorant
              data sources) z) ∂volume) ≤
      equation579RetainedBranchBoundSum certificate := by
  classical
  have hfun :
      (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (equation579AllH0FAZeroCumulantMoleculeMajorant
              data sources) z)) =
        fun z ↦
          ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
              (fun H0 ↦ H0.1.Nonempty),
            ∑ H1 : PaperLabelSubset s,
              ∑ F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈
                  (equation579UnorderedPenroseSpecification H1).range
                    (equation579UnorderedPenrosePossibleEdges H1)},
                ENNReal.ofReal
                  (equation579H0FAZeroFilteredBranchIntegrand
                    data sources H0 H1 F z) := by
    funext z
    exact ofReal_layerZeroMajorant_eq_sum_filteredBranches
      h316 sources z
  rw [hfun]
  unfold equation579RetainedBranchBoundSum
  rw [MeasureTheory.lintegral_finsetSum']
  · apply Finset.sum_le_sum
    intro H0 hH0mem
    have hH0 : H0.1.Nonempty := (Finset.mem_filter.mp hH0mem).2
    rw [MeasureTheory.lintegral_finsetSum']
    · apply Finset.sum_le_sum
      intro H1 _
      rw [MeasureTheory.lintegral_finsetSum']
      · apply Finset.sum_le_sum
        intro F _
        exact lintegral_filteredBranch_le_boundTerm
          certificate H0 hH0 H1 F
      · intro F _
        exact (aemeasurable_filteredBranchIntegrand
          h316 sources certificate H0 H1 F).ennreal_ofReal
    · intro H1 _
      refine (Finset.aemeasurable_sum
        (Finset.univ : Finset
          {output : Equation579UnorderedPenroseForest H1 //
            output ∈
              (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)})
        (fun F _ ↦
          (aemeasurable_filteredBranchIntegrand
            h316 sources certificate H0 H1 F).ennreal_ofReal)).congr ?_
      filter_upwards [] with z
      simp only [Finset.sum_apply]
  · intro H0 _
    refine (Finset.aemeasurable_sum
      (Finset.univ : Finset (PaperLabelSubset s))
      (fun H1 _ ↦
        Finset.aemeasurable_sum
          (Finset.univ : Finset
            {output : Equation579UnorderedPenroseForest H1 //
              output ∈
                (equation579UnorderedPenroseSpecification H1).range
                  (equation579UnorderedPenrosePossibleEdges H1)})
          (fun F _ ↦
            (aemeasurable_filteredBranchIntegrand
              h316 sources certificate H0 H1 F).ennreal_ofReal))).congr ?_
    filter_upwards [] with z
    simp only [Finset.sum_apply]

/-- A termwise retained-branch certificate and its exact finite bound-sum
estimate transfer the caller's chosen real power to the full majorant
integral.  No positivity or decay of the exponent is asserted. -/
theorem lintegral_layerZeroMajorant_le_rpow_of_retainedBranchCertificate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (certificate :
      Equation579RetainedBranchIntegralCertificate data sources)
    (sourceRate : ℝ)
    (hboundSum : equation579RetainedBranchBoundSum certificate ≤
      ENNReal.ofReal (parameters.epsilon ^ sourceRate)) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (equation579AllH0FAZeroCumulantMoleculeMajorant
              data sources) z) ∂volume) ≤
      ENNReal.ofReal (parameters.epsilon ^ sourceRate) :=
  (lintegral_layerZeroMajorant_le_retainedBranchBoundSum
    h316 sources certificate).trans hboundSum

end

end Boltzmann.Main
