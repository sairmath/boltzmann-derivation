module

public import Boltzmann.Estimates.Proposition518Equation579FixedNAmbientIntegralTsum
public import Boltzmann.Estimates.Proposition518Equation579H0FilteredRealCoefficientSeries

/-!
# Canonical-H0 ambient integration of the equation-(5.79) coefficient series

## Paper source and analytic scope

On printed page 55, equations (5.74)--(5.79) keep the ambient configuration
`z_s` fixed and integrate only the tail variables.  This module establishes a
separate analytic seam: integration of the already constructed real
coefficient series over the full paper-configuration carrier.  It does not
identify that new ambient integral with any integral displayed in the paper.

The literal tensor carrier `H` and canonical filter `H0` remain independent.
Automatic integrability is used only under the explicit hypothesis
`H.1 = paperParticleLabelSet s`.  Probability normalization then controls the
full tensor through the one-based/zero-based measurable equivalence proved
upstream.  No equality `H = H0` is introduced.

## Exact finite algebra and dominated convergence

Every exact Boolean Penrose multiplier is measurable and has norm at most one.
The two finite sums over the retained carrier `H1` and certified concrete
Penrose output `F` therefore preserve integrability.  For the particle-number
series, a nonnegative majorant sums the unmodified coefficient over all such
`H1/F` pairs.  The fixed-sector summability theorem and the full-tensor
ambient-integrability theorem make its `tsum` integrable, so dominated
convergence gives the exact `HasSum` of ambient integrals.

## Printed boundary and nonclaims

The printed close/far factors are also proved directly measurable and bounded.
The summands in both public `HasSum` theorems remain the exact Boolean
fixed-`n` canonical-`H0` sums.  Only the final limit integral is transported
to the printed ambient representation, using the existing almost-everywhere
contact-boundary theorem and `integral_congr_ae`.  No pointwise or termwise
exact-to-printed equality is asserted.

For a proper `H`, the available tensor majorant has no density decay in the
complementary velocity coordinates, so no unconditional full-volume
integrability is claimed.  The concrete certified Penrose outputs are not
identified with all paper forests.  This module constructs no cumulant
identity, no complete forest sum, no full equation (5.79), no estimates
(5.81)--(5.82) from printed page 56, and no proof of Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory Metric
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem finset_prod_eq_zero_or_one
    {Edge : Type*} [DecidableEq Edge]
    (A : Finset Edge) (factor : Edge → ℝ)
    (hfactor : ∀ edge ∈ A, factor edge = 0 ∨ factor edge = 1) :
    (∏ edge ∈ A, factor edge) = 0 ∨
      (∏ edge ∈ A, factor edge) = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert edge A hedge ih =>
      rw [Finset.prod_insert hedge]
      rcases hfactor edge (by simp) with hedgeZero | hedgeOne
      · simp [hedgeZero]
      · rw [hedgeOne, one_mul]
        apply ih
        intro current hcurrent
        exact hfactor current (by simp [hcurrent])

private theorem measurable_equation579UnorderedPenroseEdgeDistance
    {d s : ℕ} {H1 : PaperLabelSubset s}
    (edge : Equation579UnorderedPenroseEdge H1) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579UnorderedPenroseEdgeDistance z edge) := by
  rcases edge with ⟨edge, hedge⟩
  induction edge using Sym2.inductionOn with
  | _ first second =>
      change Measurable (fun z : PaperConfiguration d s ↦
        dist
          (Boltzmann.position (z ⟨first.1, first.2.1⟩))
          (Boltzmann.position (z ⟨second.1, second.2.1⟩)))
      unfold Boltzmann.position
      exact (measurable_fst.comp
        (measurable_pi_apply
          (⟨first.1, first.2.1⟩ : PaperParticleLabel s))).dist
        (measurable_fst.comp
          (measurable_pi_apply
            (⟨second.1, second.2.1⟩ : PaperParticleLabel s)))

private theorem measurable_equation579UnorderedPenroseCloseIndicator
    {d s : ℕ} {H1 : PaperLabelSubset s} (epsilon : ℝ)
    (edge : Equation579UnorderedPenroseEdge H1) :
    Measurable (fun z : PaperConfiguration d s ↦
      penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge)) := by
  unfold penroseEventIndicator equation579UnorderedPenroseCloseEvent
  apply Measurable.ite
  · exact measurableSet_le
      (measurable_equation579UnorderedPenroseEdgeDistance edge)
      measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem measurable_equation579UnorderedPenrosePrintedFarIndicator
    {d s : ℕ} {H1 : PaperLabelSubset s} (epsilon : ℝ)
    (edge : Equation579UnorderedPenroseEdge H1) :
    Measurable (fun z : PaperConfiguration d s ↦
      penroseEventIndicator
        (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) := by
  unfold penroseEventIndicator equation579UnorderedPenrosePrintedFarEvent
  apply Measurable.ite
  · exact measurableSet_le measurable_const
      (measurable_equation579UnorderedPenroseEdgeDistance edge)
  · exact measurable_const
  · exact measurable_const

private theorem measurable_equation579FixedPenroseMultiplier
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z epsilon)) := by
  unfold equation579FixedPenroseMultiplier
  have hselected : Measurable (fun z : PaperConfiguration d s ↦
      ∏ edge ∈
          (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge)) := by
    apply Finset.measurable_prod
    intro edge _
    exact measurable_equation579UnorderedPenroseCloseIndicator
      epsilon edge
  have hallowed : Measurable (fun z : PaperConfiguration d s ↦
      ∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
        (1 - penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge))) := by
    apply Finset.measurable_prod
    intro edge _
    exact measurable_const.sub
      (measurable_equation579UnorderedPenroseCloseIndicator
        epsilon edge)
  exact (measurable_const.mul hselected).mul hallowed

private theorem norm_equation579FixedPenroseMultiplier_le_one
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) (z : PaperConfiguration d s) :
    ‖equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z epsilon)‖ ≤ 1 := by
  have hselected :
      (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge)) = 0 ∨
        (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge)) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
  have hallowed :
      (∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          (1 - penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge))) = 0 ∨
        (∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          (1 - penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge))) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
  rcases hselected with hselected | hselected <;>
    rcases hallowed with hallowed | hallowed <;>
    simp [equation579FixedPenroseMultiplier, hselected, hallowed]

private noncomputable def equation579PrintedPenroseFactor
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) (z : PaperConfiguration d s) : ℝ :=
  (((-1 : ℝ) ^
      (H1.1.card +
        ((equation579UnorderedPenroseSpecification H1).selected F.1).card)) *
    (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
      penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge)) *
  ∏ edge ∈ penroseAllowedSet
      (equation579UnorderedPenrosePossibleEdges H1)
      ((equation579UnorderedPenroseSpecification H1).selected F.1)
      ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
    penroseEventIndicator
      (equation579UnorderedPenrosePrintedFarEvent z epsilon edge))

private theorem measurable_equation579PrintedPenroseFactor
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) :
    Measurable (equation579PrintedPenroseFactor
      (d := d) H1 F epsilon) := by
  unfold equation579PrintedPenroseFactor
  have hselected : Measurable (fun z : PaperConfiguration d s ↦
      ∏ edge ∈
          (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge)) := by
    apply Finset.measurable_prod
    intro edge _
    exact measurable_equation579UnorderedPenroseCloseIndicator
      epsilon edge
  have hallowed : Measurable (fun z : PaperConfiguration d s ↦
      ∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
        penroseEventIndicator
          (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) := by
    apply Finset.measurable_prod
    intro edge _
    exact measurable_equation579UnorderedPenrosePrintedFarIndicator
      epsilon edge
  exact (measurable_const.mul hselected).mul hallowed

private theorem norm_equation579PrintedPenroseFactor_le_one
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) (z : PaperConfiguration d s) :
    ‖equation579PrintedPenroseFactor H1 F epsilon z‖ ≤ 1 := by
  have hselected :
      (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge)) = 0 ∨
        (∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
          penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent z epsilon edge)) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
  have hallowed :
      (∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          penroseEventIndicator
            (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) = 0 ∨
        (∏ edge ∈ penroseAllowedSet
          (equation579UnorderedPenrosePossibleEdges H1)
          ((equation579UnorderedPenroseSpecification H1).selected F.1)
          ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
          penroseEventIndicator
            (equation579UnorderedPenrosePrintedFarEvent z epsilon edge)) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : equation579UnorderedPenrosePrintedFarEvent z epsilon edge
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
  rcases hselected with hselected | hselected <;>
    rcases hallowed with hallowed | hallowed <;>
    simp [equation579PrintedPenroseFactor, hselected, hallowed]

private theorem integrable_equation579FixedNRealCoefficient_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) (n : ℕ) :
    Integrable (fun z : PaperConfiguration d s ↦
      equation579FixedNRealCoefficient data H n H1 z) := by
  have hsum := integrable_tsum_equation579FixedNRealCoefficient_of_full
    h316 H H1 hHfull
  apply hsum.mono_nonneg
    (measurable_equation579FixedNRealCoefficient
      h316 H n H1).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z ↦
      equation579FixedNRealCoefficient_nonnegative h316 H n H1 z
  · exact Filter.Eventually.of_forall fun z ↦
      (summable_equation579FixedNRealCoefficient h316 H H1 z).le_tsum n
        (fun m _ ↦
          equation579FixedNRealCoefficient_nonnegative h316 H m H1 z)

private theorem integrable_equation579AmbientSeriesRealCoefficient_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (equation579AmbientSeriesRealCoefficient data H H1) := by
  have hsum := integrable_tsum_equation579FixedNRealCoefficient_of_full
    h316 H H1 hHfull
  apply hsum.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simpa [equation579AmbientSeriesRealCoefficient] using
      (tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries
        h316 H H1 z)

/-- For a full literal tensor carrier `H`, every fixed particle-number
canonical-`H0` exact Boolean sum is integrable over the full ambient
paper-configuration space. -/
theorem integrable_equation579H0FilteredFixedNRealCoefficientSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) (n : ℕ) :
    Integrable (equation579H0FilteredFixedNRealCoefficientSum
      data H H0 n) := by
  classical
  unfold equation579H0FilteredFixedNRealCoefficientSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  apply integrable_finsetSum Finset.univ
  intro H1 _
  apply integrable_finsetSum Finset.univ
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    exact (integrable_equation579FixedNRealCoefficient_of_full
      h316 H H1 hHfull n).mul_bdd
        (measurable_equation579FixedPenroseMultiplier
          H1 F parameters.epsilon).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦
          norm_equation579FixedPenroseMultiplier_le_one
            H1 F parameters.epsilon z)
  · simp only [hH0, ite_false]
    simp

/-- For a full literal tensor carrier `H`, the exact canonical-`H0`
ambient-series sum is integrable over the full paper-configuration space. -/
theorem integrable_equation579H0FilteredAmbientSeriesSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (equation579H0FilteredAmbientSeriesSum data H H0) := by
  classical
  unfold equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  apply integrable_finsetSum Finset.univ
  intro H1 _
  apply integrable_finsetSum Finset.univ
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    exact (integrable_equation579AmbientSeriesRealCoefficient_of_full
      h316 H H1 hHfull).mul_bdd
        (measurable_equation579FixedPenroseMultiplier
          H1 F parameters.epsilon).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦
          norm_equation579FixedPenroseMultiplier_le_one
            H1 F parameters.epsilon z)
  · simp only [hH0, ite_false]
    simp

private theorem integrable_tsum_equation579H0FilteredFixedNRealCoefficientSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ,
        equation579H0FilteredFixedNRealCoefficientSum data H H0 n z) := by
  apply (integrable_equation579H0FilteredAmbientSeriesSum_of_full
    h316 H H0 hHfull).congr
  exact Filter.Eventually.of_forall fun z ↦
    (tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum
      h316 H H0 z).symm

/-- For a full literal tensor carrier `H`, the printed close/far
canonical-`H0` ambient-series sum is directly measurable, bounded by
integrable coefficient terms, and hence integrable. -/
theorem integrable_equation579H0FilteredAmbientSeriesPrintedSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (equation579H0FilteredAmbientSeriesPrintedSum data H H0) := by
  classical
  unfold equation579H0FilteredAmbientSeriesPrintedSum
    equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
  change Integrable (fun z : PaperConfiguration d s ↦
    ∑ H1, ∑ F,
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579AmbientSeriesRealCoefficient data H H1 z *
          equation579PrintedPenroseFactor H1 F
            parameters.epsilon z
      else 0)
  apply integrable_finsetSum Finset.univ
  intro H1 _
  apply integrable_finsetSum Finset.univ
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    exact (integrable_equation579AmbientSeriesRealCoefficient_of_full
      h316 H H1 hHfull).mul_bdd
        (measurable_equation579PrintedPenroseFactor
          H1 F parameters.epsilon).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦
          norm_equation579PrintedPenroseFactor_le_one
            H1 F parameters.epsilon z)
  · simp only [hH0, ite_false]
    simp

private noncomputable def
    equation579H0FilteredAbsoluteCoefficientBound
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H : PaperLabelSubset s) (n : ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H1 : PaperLabelSubset s,
    ∑ _F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      equation579FixedNRealCoefficient data H n H1 z

private theorem
    norm_equation579H0FilteredFixedNRealCoefficientSum_le_bound
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s) (n : ℕ)
    (z : PaperConfiguration d s) :
    ‖equation579H0FilteredFixedNRealCoefficientSum data H H0 n z‖ ≤
      equation579H0FilteredAbsoluteCoefficientBound data H n z := by
  classical
  unfold equation579H0FilteredFixedNRealCoefficientSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    equation579H0FilteredAbsoluteCoefficientBound
  calc
    ‖∑ H1, ∑ F,
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          equation579FixedNRealCoefficient data H n H1 z *
            equation579FixedPenroseMultiplier H1.1.card
              (equation579UnorderedPenrosePossibleEdges H1)
              (equation579UnorderedPenroseSpecification H1) F
              (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
        else 0‖ ≤
        ∑ H1, ‖∑ F,
          if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0 then
            equation579FixedNRealCoefficient data H n H1 z *
              equation579FixedPenroseMultiplier H1.1.card
                (equation579UnorderedPenrosePossibleEdges H1)
                (equation579UnorderedPenroseSpecification H1) F
                (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
          else 0‖ := by
      exact norm_sum_le (Finset.univ : Finset (PaperLabelSubset s))
          (fun H1 ↦ ∑ F,
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
              equation579FixedNRealCoefficient data H n H1 z *
                equation579FixedPenroseMultiplier H1.1.card
                  (equation579UnorderedPenrosePossibleEdges H1)
                  (equation579UnorderedPenroseSpecification H1) F
                  (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
            else 0)
    _ ≤ ∑ H1, ∑ F,
        ‖if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0 then
            equation579FixedNRealCoefficient data H n H1 z *
              equation579FixedPenroseMultiplier H1.1.card
                (equation579UnorderedPenrosePossibleEdges H1)
                (equation579UnorderedPenroseSpecification H1) F
                (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
          else 0‖ := by
      apply Finset.sum_le_sum
      intro H1 _
      exact norm_sum_le (Finset.univ : Finset
          {output : Equation579UnorderedPenroseForest H1 //
            output ∈ (equation579UnorderedPenroseSpecification H1).range
              (equation579UnorderedPenrosePossibleEdges H1)})
          (fun F ↦
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
              equation579FixedNRealCoefficient data H n H1 z *
                equation579FixedPenroseMultiplier H1.1.card
                  (equation579UnorderedPenrosePossibleEdges H1)
                  (equation579UnorderedPenroseSpecification H1) F
                  (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
            else 0)
    _ ≤ ∑ H1, ∑ _F,
        equation579FixedNRealCoefficient data H n H1 z := by
      apply Finset.sum_le_sum
      intro H1 _
      apply Finset.sum_le_sum
      intro F _
      by_cases hH0 :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp only [hH0, ite_true, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg
            (equation579FixedNRealCoefficient_nonnegative
              h316 H n H1 z)]
        exact mul_le_of_le_one_right
          (equation579FixedNRealCoefficient_nonnegative h316 H n H1 z)
          (norm_equation579FixedPenroseMultiplier_le_one
            H1 F parameters.epsilon z)
      · simp only [hH0, ite_false, norm_zero]
        exact equation579FixedNRealCoefficient_nonnegative h316 H n H1 z

private theorem
    summable_equation579H0FilteredAbsoluteCoefficientBound
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (z : PaperConfiguration d s) :
    Summable (fun n : ℕ ↦
      equation579H0FilteredAbsoluteCoefficientBound data H n z) := by
  classical
  unfold equation579H0FilteredAbsoluteCoefficientBound
  apply summable_sum
  intro H1 _
  apply summable_sum
  intro F _
  exact summable_equation579FixedNRealCoefficient h316 H H1 z

private theorem
    integrable_tsum_equation579H0FilteredAbsoluteCoefficientBound_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ,
        equation579H0FilteredAbsoluteCoefficientBound data H n z) := by
  classical
  let finiteTsum : PaperConfiguration d s → ℝ := fun z ↦
    ∑ H1 : PaperLabelSubset s,
      ∑ _F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)},
        ∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z
  have hfinite : Integrable finiteTsum := by
    unfold finiteTsum
    apply integrable_finsetSum Finset.univ
    intro H1 _
    apply integrable_finsetSum Finset.univ
    intro F _
    exact integrable_tsum_equation579FixedNRealCoefficient_of_full
      h316 H H1 hHfull
  apply hfinite.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    have hsum : HasSum
        (fun n : ℕ ↦
          equation579H0FilteredAbsoluteCoefficientBound data H n z)
        (finiteTsum z) := by
      unfold equation579H0FilteredAbsoluteCoefficientBound finiteTsum
      apply hasSum_sum
      intro H1 _
      apply hasSum_sum
      intro F _
      exact (summable_equation579FixedNRealCoefficient
        h316 H H1 z).hasSum
    exact hsum.tsum_eq.symm

private theorem
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume)
      (∫ z : PaperConfiguration d s,
        ∑' n : ℕ,
          equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume) := by
  let bound : ℕ → PaperConfiguration d s → ℝ := fun n z ↦
    equation579H0FilteredAbsoluteCoefficientBound data H n z
  apply hasSum_integral_of_dominated_convergence bound
  · intro n
    exact (integrable_equation579H0FilteredFixedNRealCoefficientSum_of_full
      h316 H H0 hHfull n).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun z ↦
      norm_equation579H0FilteredFixedNRealCoefficientSum_le_bound
        h316 H H0 n z
  · exact Filter.Eventually.of_forall fun z ↦
      summable_equation579H0FilteredAbsoluteCoefficientBound
        h316 H z
  · unfold bound
    exact
      integrable_tsum_equation579H0FilteredAbsoluteCoefficientBound_of_full
        h316 H hHfull
  · exact Filter.Eventually.of_forall fun z ↦
      (summable_equation579H0FilteredFixedNRealCoefficientSum
        h316 H H0 z).hasSum

/-- The ambient integrals of the exact fixed-`n` canonical-`H0` sums
converge to the integral of the exact ambient-series sum. -/
theorem
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume)
      (∫ z : PaperConfiguration d s,
        equation579H0FilteredAmbientSeriesSum data H H0 z ∂volume) := by
  have h :=
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_of_full
      h316 H H0 hHfull
  have heq :
      (∫ z : PaperConfiguration d s,
        ∑' n : ℕ,
          equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume) =
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredAmbientSeriesSum data H H0 z ∂volume := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦
      tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum
        h316 H H0 z
  rw [heq] at h
  exact h

/-- The same exact fixed-`n` integral series converges to the printed
ambient integral.  Only the limit is transported through the contact-boundary
almost-everywhere equality. -/
theorem
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_eq_printed_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume)
      (∫ z : PaperConfiguration d s,
        equation579H0FilteredAmbientSeriesPrintedSum data H H0 z ∂volume) := by
  have h :=
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_of_full
      h316 H H0 hHfull
  have heq :
      (∫ z : PaperConfiguration d s,
        ∑' n : ℕ,
          equation579H0FilteredFixedNRealCoefficientSum data H H0 n z ∂volume) =
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredAmbientSeriesPrintedSum data H H0 z ∂volume :=
    integral_congr_ae
      (tsum_equation579H0FilteredFixedNRealCoefficientSum_ae_eq_ambientSeriesPrintedSum
        h316 H H0)
  rw [heq] at h
  exact h

#print axioms integrable_equation579H0FilteredFixedNRealCoefficientSum_of_full
#print axioms integrable_equation579H0FilteredAmbientSeriesSum_of_full
#print axioms integrable_equation579H0FilteredAmbientSeriesPrintedSum_of_full
#print axioms hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum_of_full
#print axioms hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_eq_printed_of_full

end

end Boltzmann.Estimates
