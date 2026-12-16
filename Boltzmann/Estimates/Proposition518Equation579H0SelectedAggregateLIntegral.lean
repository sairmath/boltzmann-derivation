module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoverageCandidateBridge
public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestPreAbsorption
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Integrating the corrected selected majorant at one H0

## Source map and scope

The initial-value clause of equation (3.16), printed on page 34, identifies
`data.fA 0` with the time-zero one-particle density.  Its exact content here
is `Proposition325InitialApproximation`; together with the stored probability
normalization, it makes the absolute mass one.  The representation-neutral
core uses only that clause.  The pre-existing equation-(3.16) interfaces are
retained as one-way wrappers through the first projection of
`Proposition325Equation316`.

Equations (5.79)--(5.80), printed on page 55, motivate the corrected local
coverage coefficient and selected-close majorant.  The Lean implementation
makes the explicit carrier choice `H = H0`; this is not an identification
asserted by the paper.  Every branch retains the literal `H1`, certified
output `F`, and dependent equality `h0Candidate F = H0`.  The coverage
series and selected-close product use the same `parameters.epsilon`.

The corrected coverage series is measurable by combining the local
zero-one external indicator, joint measurability of every tail integrand,
parametric `lintegral`, and measurability of the countable tail `tsum`.
The selected-close product is a finite product of measurable closed-distance
events.  These facts justify two applications of `lintegral_finsetSum'` to
the finite dependent sums over `H1` and certified outputs.  Thus the literal
local aggregate integrates exactly to the already public
`equation579H0SelectedPreAbsorptionIntegralSum`; there is no
aggregate-to-termwise inference.  The full-configuration self-carrier
selected majorant is also exposed as measurable, so a downstream finite
outer sum over targets can use `lintegral_finsetSum'` without rebuilding the
local branch analysis.

The public full-configuration integral identity uses the exact product-measure
split `lintegral_cumulantTerm_eq`.  The complement density has mass one by the
initial-value clause of equation (3.16), while the selected majorant factors
exactly through `restrictPaperConfiguration H0`.  The signed-series public
bound applies the existing pointwise absolute bound from the canonical signed
`H0` ambient series to that selected majorant.  Equation (5.70), printed on
page 54, is the inherited layer-zero cumulant target; equations
(5.79)--(5.80), printed on page 55, provide the aggregate/selected-forest
context; and equations (5.81)--(5.82), printed on page 56, motivate the
downstream analytic rate.

## Representation boundary and nonclaims

All four public statements concern one fixed `H0`; there is no outer sum over
`H0` and no coarse `2^s` loss.  They preserve the full ambient
configuration on the signed-series side and do not claim that the series
itself factors through `H0`.  Only its corrected selected majorant is
transported through restriction.

The one-way legacy wrappers neither reconstruct a complete formula package
from the initial approximation nor assert an equivalence between those
representations.  In particular, no aggregate identity is inverted to infer
an individual summand.

No infinite sum is interchanged with an integral.  No finiteness,
integrability, spatial-density bound, coverage power, output-count estimate,
uniform exponent, epsilon threshold, or decay rate is proved.  In particular,
the extended-real branch sum may equal `top`.

This module constructs no signed cumulant representation, source family,
molecule, forest-range identification, cancellation, or outer-`H0`
aggregation.  It does not prove full equation (5.79), either displayed
equation (5.81) or (5.82), Proposition 5.18, the missing `B0` estimate, a
zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem local_measurable_retainedPairwiseNonoverlapIndicator
    {d : ℕ} {P : Type*} [Fintype P] (epsilon : ℝ) :
    Measurable (fun retained : P → Boltzmann.Position d ↦
      retainedPairwiseNonoverlapIndicator retained epsilon) := by
  classical
  unfold retainedPairwiseNonoverlapIndicator
  apply Measurable.ite
  · change MeasurableSet {retained : P → Boltzmann.Position d |
      ∀ p q, p ≠ q → epsilon ≤ dist (retained p) (retained q)}
    measurability
  · exact measurable_const
  · exact measurable_const

private theorem local_measurable_h0RestrictedExternalIndicator
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (epsilon : ℝ) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon) := by
  classical
  unfold equation579H0RestrictedExternalIndicator
  apply Measurable.mul
  · exact (local_measurable_retainedPairwiseNonoverlapIndicator
      (d := d) (P := Equation580RetainedLabel H1) epsilon).comp (by
        apply Measurable.of_eval
        intro retainedLabel
        exact measurable_fst.comp (measurable_pi_apply
          (⟨retainedLabel.1, hH1 retainedLabel.2⟩ :
            {label : ℕ // label ∈ H0.1})))
  · apply Measurable.ite
    · change MeasurableSet {zH0 : LabelConfiguration d H0.1 |
        ∀ (retainedLabel : Equation580RetainedLabel H1)
          (complementLabel : {label : ℕ //
            label ∈ H0.1 ∧ label ∉ H1.1}),
          epsilon ≤ dist
            (Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
            (Boltzmann.position
              (zH0 ⟨complementLabel.1, complementLabel.2.1⟩))}
      rw [show {zH0 : LabelConfiguration d H0.1 |
          ∀ (retainedLabel : Equation580RetainedLabel H1)
            (complementLabel : {label : ℕ //
              label ∈ H0.1 ∧ label ∉ H1.1}),
            epsilon ≤ dist
              (Boltzmann.position
                (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
              (Boltzmann.position
                (zH0 ⟨complementLabel.1, complementLabel.2.1⟩))} =
        ⋂ retainedLabel : Equation580RetainedLabel H1,
          ⋂ complementLabel : {label : ℕ //
            label ∈ H0.1 ∧ label ∉ H1.1},
            {zH0 : LabelConfiguration d H0.1 |
              epsilon ≤ dist
                (Boltzmann.position
                  (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
                (Boltzmann.position
                  (zH0 ⟨complementLabel.1, complementLabel.2.1⟩))} by
            ext zH0
            simp]
      apply MeasurableSet.iInter
      intro retainedLabel
      apply MeasurableSet.iInter
      intro complementLabel
      apply measurableSet_le measurable_const
      exact
        (measurable_fst.comp (measurable_pi_apply
          (⟨retainedLabel.1, hH1 retainedLabel.2⟩ :
            {label : ℕ // label ∈ H0.1}))).dist
          (measurable_fst.comp (measurable_pi_apply
            (⟨complementLabel.1, complementLabel.2.1⟩ :
              {label : ℕ // label ∈ H0.1})))
    · exact measurable_const
    · exact measurable_const

noncomputable instance local_configuration_volume_sigmaFinite
    {d n : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

private theorem local_measurable_retainedTailCoverageIndicator_joint
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (epsilon : ℝ) :
    Measurable (fun retainedTail :
        (P → Boltzmann.Position d) × (Q → Boltzmann.Position d) ↦
      retainedTailCoverageIndicator retainedTail.1 retainedTail.2 epsilon) := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.measurable_prod
  intro p _
  apply Measurable.ite
  · change MeasurableSet {retainedTail :
      (P → Boltzmann.Position d) × (Q → Boltzmann.Position d) |
        ∃ q, dist (retainedTail.1 p) (retainedTail.2 q) ≤ epsilon}
    measurability
  · exact measurable_const
  · exact measurable_const

private theorem local_measurable_h0RestrictedTailIntegrand_joint
    {d s n : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun zz :
        LabelConfiguration d H0.1 × Boltzmann.Configuration d n ↦
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zz.1 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zz.2 (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zz.2) := by
  have hcoverage :=
    local_measurable_retainedTailCoverageIndicator_joint
      (d := d) (P := Equation580RetainedLabel H1)
      (Q := Equation580TailLabel s n) epsilon
  have hpositions : Measurable (fun zz :
      LabelConfiguration d H0.1 × Boltzmann.Configuration d n ↦
      ((fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zz.1 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)),
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zz.2 (equation580TailLabelEquivFin s n tailLabel))))) := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro retainedLabel
      exact measurable_fst.comp
        ((measurable_pi_apply
          (⟨retainedLabel.1, hH1 retainedLabel.2⟩ :
            {label : ℕ // label ∈ H0.1})).comp measurable_fst)
    · apply Measurable.of_eval
      intro tailLabel
      exact measurable_fst.comp
        ((measurable_pi_apply
          (equation580TailLabelEquivFin s n tailLabel)).comp measurable_snd)
  exact (hcoverage.comp hpositions).mul
    ((measurable_productDensity f0.measurable_toFun).comp measurable_snd)

private theorem local_measurable_h0RestrictedCoverageSeries
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
        H0 H1 hH1 zH0 epsilon f0) := by
  unfold grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
  apply Measurable.mul
  · exact local_measurable_h0RestrictedExternalIndicator
      H0 H1 hH1 epsilon
  · apply Measurable.mul measurable_const
    apply Measurable.tsum
    intro n
    apply Measurable.mul measurable_const
    apply Measurable.mul measurable_const
    exact (local_measurable_h0RestrictedTailIntegrand_joint
      (n := n) H0 H1 hH1 epsilon f0).lintegral_prod_right

private theorem local_measurable_h0LocalAmbientSeriesRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      equation579H0LocalAmbientSeriesRealCoefficient
        data H H0 hH H1 zH0) := by
  classical
  unfold equation579H0LocalAmbientSeriesRealCoefficient
  by_cases hH1 : H1.1 ⊆ H0.1
  · simp only [hH1, dite_eq_left]
    apply Measurable.ennreal_toReal
    apply Measurable.mul
    · apply Finset.measurable_prod
      intro label _
      exact data.initialOneParticleDensity.measurable_toFun.comp
        (measurable_pi_apply
          (⟨label.1, hH label.2⟩ : {label : ℕ // label ∈ H0.1}))
    · exact local_measurable_h0RestrictedCoverageSeries
        H0 H1 hH1 parameters.epsilon data.initialOneParticleDensity
  · simp only [hH1]
    exact measurable_const

private theorem local_measurable_h0SelectedEdgeDistance
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      equation579H0SelectedEdgeDistance H0 H1 F hretained zH0 edge) := by
  unfold equation579H0SelectedEdgeDistance
  induction equation579H0SelectedEdge H0 H1 F hretained edge using
      Sym2.inductionOn with
  | _ first second =>
      have hfirst : Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
          Boltzmann.position (zH0 first)) :=
        measurable_fst.comp (measurable_pi_apply first)
      have hsecond : Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
          Boltzmann.position (zH0 second)) :=
        measurable_fst.comp (measurable_pi_apply second)
      exact hfirst.dist hsecond

private noncomputable def localEquation579H0SelectedCloseProductENNReal
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ) : ℝ≥0∞ :=
  ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
    if equation579H0SelectedEdgeDistance
        H0 H1 F hretained zH0 edge ≤ epsilon then 1 else 0

private theorem local_measurable_h0SelectedCloseProductENNReal
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (epsilon : ℝ) :
    Measurable (localEquation579H0SelectedCloseProductENNReal
      H0 H1 F hretained (d := d) (epsilon := epsilon)) := by
  classical
  unfold localEquation579H0SelectedCloseProductENNReal
  apply Finset.measurable_prod
  intro edge _
  apply Measurable.ite
  · exact measurableSet_le
      (local_measurable_h0SelectedEdgeDistance
        H0 H1 F hretained edge) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem local_h0SelectedCloseProductENNReal_eq_ofReal
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ) :
    localEquation579H0SelectedCloseProductENNReal
        H0 H1 F hretained zH0 epsilon =
      ENNReal.ofReal (equation579H0SelectedCloseProduct
        H0 H1 F hretained zH0 epsilon) := by
  classical
  change
    (∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
      if equation579H0SelectedEdgeDistance
          H0 H1 F hretained zH0 edge ≤ epsilon then 1 else 0) =
    ENNReal.ofReal
      (∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
          edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
        penroseEventIndicator
          (equation579H0SelectedEdgeDistance
            H0 H1 F hretained zH0 edge ≤ epsilon))
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro edge _
    by_cases hclose : equation579H0SelectedEdgeDistance
        H0 H1 F hretained zH0 edge ≤ epsilon
    · simp [hclose, penroseEventIndicator]
    · simp [hclose, penroseEventIndicator]
  · intro edge _
    by_cases hclose : equation579H0SelectedEdgeDistance
        H0 H1 F hretained zH0 edge ≤ epsilon
    · simp [hclose, penroseEventIndicator]
    · simp [hclose, penroseEventIndicator]

/-- One exact filtered selected-majorant branch on the literal local carrier. -/
private noncomputable def localEquation579H0SelectedBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (zH0 : LabelConfiguration d H0.1) : ℝ≥0∞ := by
  classical
  exact if hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0 then
    ENNReal.ofReal
      (equation579H0LocalAmbientSeriesRealCoefficient
          data H0 H0 (fun _ h ↦ h) H1 zH0 *
        equation579H0SelectedCloseProduct
          H0 H1 F hretained zH0 parameters.epsilon)
  else 0

private theorem local_measurable_h0SelectedBranchIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    Measurable (localEquation579H0SelectedBranchIntegrand
      data H0 H1 F) := by
  classical
  unfold localEquation579H0SelectedBranchIntegrand
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, dite_eq_left]
    have hpoint :
        (fun zH0 : LabelConfiguration d H0.1 ↦
          ENNReal.ofReal
            (equation579H0LocalAmbientSeriesRealCoefficient
                data H0 H0 (fun _ h ↦ h) H1 zH0 *
              equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon)) =
          fun zH0 ↦
            ENNReal.ofReal
                (equation579H0LocalAmbientSeriesRealCoefficient
                  data H0 H0 (fun _ h ↦ h) H1 zH0) *
              localEquation579H0SelectedCloseProductENNReal
                H0 H1 F hretained zH0 parameters.epsilon := by
      funext zH0
      rw [ENNReal.ofReal_mul
        (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
          data H0 H0 (fun _ h ↦ h) H1 zH0),
        local_h0SelectedCloseProductENNReal_eq_ofReal]
    rw [hpoint]
    exact
      (local_measurable_h0LocalAmbientSeriesRealCoefficient
        data H0 H0 (fun _ h ↦ h) H1).ennreal_ofReal.mul
        (local_measurable_h0SelectedCloseProductENNReal
          H0 H1 F hretained parameters.epsilon)
  · simp only [hretained]
    exact measurable_const

/-- Clean fixed-branch measurability seam for the exact corrected local
coefficient and selected-close product. -/
private theorem
    local_measurable_ofReal_h0LocalAmbientSeriesRealCoefficient_mul_selectedClose
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      ENNReal.ofReal
        (equation579H0LocalAmbientSeriesRealCoefficient
            data H0 H0 (fun _ h ↦ h) H1 zH0 *
          equation579H0SelectedCloseProduct
            H0 H1 F hretained zH0 parameters.epsilon)) := by
  have hpoint :
      (fun zH0 : LabelConfiguration d H0.1 ↦
        ENNReal.ofReal
          (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0 *
            equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon)) =
        fun zH0 ↦
          ENNReal.ofReal
              (equation579H0LocalAmbientSeriesRealCoefficient
                data H0 H0 (fun _ h ↦ h) H1 zH0) *
            localEquation579H0SelectedCloseProductENNReal
              H0 H1 F hretained zH0 parameters.epsilon := by
    funext zH0
    rw [ENNReal.ofReal_mul
      (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
        data H0 H0 (fun _ h ↦ h) H1 zH0),
      local_h0SelectedCloseProductENNReal_eq_ofReal]
  rw [hpoint]
  exact
    (local_measurable_h0LocalAmbientSeriesRealCoefficient
      data H0 H0 (fun _ h ↦ h) H1).ennreal_ofReal.mul
      (local_measurable_h0SelectedCloseProductENNReal
        H0 H1 F hretained parameters.epsilon)

/-- Literal finite local selected-majorant integrand. -/
private noncomputable def localEquation579H0SelectedAggregateIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (zH0 : LabelConfiguration d H0.1) : ℝ≥0∞ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      localEquation579H0SelectedBranchIntegrand data H0 H1 F zH0

private noncomputable def localEquation579H0SelectedAggregateRealIntegrand
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (zH0 : LabelConfiguration d H0.1) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579H0LocalAmbientSeriesRealCoefficient
            data H0 H0 (fun _ h ↦ h) H1 zH0 *
          equation579H0SelectedCloseProduct
            H0 H1 F hretained zH0 parameters.epsilon
      else 0

private theorem local_h0SelectedCloseProduct_nonnegative
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (zH0 : LabelConfiguration d H0.1) (epsilon : ℝ) :
    0 ≤ equation579H0SelectedCloseProduct
      H0 H1 F hretained zH0 epsilon := by
  classical
  change 0 ≤ ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
    penroseEventIndicator
      (equation579H0SelectedEdgeDistance
        H0 H1 F hretained zH0 edge ≤ epsilon)
  apply Finset.prod_nonneg
  intro edge _
  by_cases hclose : equation579H0SelectedEdgeDistance
      H0 H1 F hretained zH0 edge ≤ epsilon
  · simp [hclose, penroseEventIndicator]
  · simp [hclose, penroseEventIndicator]

private theorem local_selectedAggregateReal_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    0 ≤ localEquation579H0SelectedAggregateRealIntegrand data H0 zH0 := by
  classical
  unfold localEquation579H0SelectedAggregateRealIntegrand
  apply Finset.sum_nonneg
  intro H1 _
  apply Finset.sum_nonneg
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, dite_eq_left]
    exact mul_nonneg
      (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
        data H0 H0 (fun _ h ↦ h) H1 zH0)
      (local_h0SelectedCloseProduct_nonnegative
        H0 H1 F hretained zH0 parameters.epsilon)
  · simp [hretained]

private theorem local_measurable_h0SelectedCloseProduct
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    (epsilon : ℝ) :
    Measurable (fun zH0 : LabelConfiguration d H0.1 ↦
      equation579H0SelectedCloseProduct
        H0 H1 F hretained zH0 epsilon) := by
  classical
  have hpoint :
      (fun zH0 : LabelConfiguration d H0.1 ↦
        equation579H0SelectedCloseProduct
          H0 H1 F hretained zH0 epsilon) =
      fun zH0 ↦
        ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
          penroseEventIndicator
            (equation579H0SelectedEdgeDistance
              H0 H1 F hretained zH0 edge ≤ epsilon) := by
    rfl
  rw [hpoint]
  apply Finset.measurable_prod
  intro edge _
  unfold penroseEventIndicator
  apply Measurable.ite
  · exact measurableSet_le
      (local_measurable_h0SelectedEdgeDistance
        H0 H1 F hretained edge) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem local_measurable_selectedAggregateReal
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    Measurable (localEquation579H0SelectedAggregateRealIntegrand
      data H0) := by
  classical
  unfold localEquation579H0SelectedAggregateRealIntegrand
  apply Finset.measurable_sum
  intro H1 _
  apply Finset.measurable_sum
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, dite_eq_left]
    exact
      (local_measurable_h0LocalAmbientSeriesRealCoefficient
        data H0 H0 (fun _ h ↦ h) H1).mul
        (local_measurable_h0SelectedCloseProduct
          H0 H1 F hretained parameters.epsilon)
  · simp only [hretained]
    exact measurable_const

private theorem local_selectedAggregate_eq_ofReal_realAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    localEquation579H0SelectedAggregateIntegrand data H0 zH0 =
      ENNReal.ofReal
        (localEquation579H0SelectedAggregateRealIntegrand data H0 zH0) := by
  classical
  unfold localEquation579H0SelectedAggregateIntegrand
    localEquation579H0SelectedAggregateRealIntegrand
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro H1 _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro F _
      unfold localEquation579H0SelectedBranchIntegrand
      by_cases hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp [hretained]
      · simp [hretained]
    · intro F _
      by_cases hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp only [hretained, dite_eq_left]
        exact mul_nonneg
          (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
            data H0 H0 (fun _ h ↦ h) H1 zH0)
          (local_h0SelectedCloseProduct_nonnegative
            H0 H1 F hretained zH0 parameters.epsilon)
      · simp [hretained]
  · intro H1 _
    apply Finset.sum_nonneg
    intro F _
    by_cases hretained :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
    · simp only [hretained, dite_eq_left]
      exact mul_nonneg
        (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
          data H0 H0 (fun _ h ↦ h) H1 zH0)
        (local_h0SelectedCloseProduct_nonnegative
          H0 H1 F hretained zH0 parameters.epsilon)
    · simp [hretained]

private theorem local_restrict_h0_extension
    {d s : ℕ} (H0 : PaperLabelSubset s)
    (zH0 : LabelConfiguration d H0.1) :
    restrictPaperConfiguration H0
        (equation579H0PaperConfigurationExtension H0 zH0) = zH0 := by
  funext label
  simp [restrictPaperConfiguration,
    equation579H0PaperConfigurationExtension]

private theorem local_selectedAggregateReal_eq_selectedMajorant_extension
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    localEquation579H0SelectedAggregateRealIntegrand data H0 zH0 =
      equation579H0RestrictedSelectedMajorant data H0 H0 (fun _ h ↦ h)
        (equation579H0PaperConfigurationExtension H0 zH0) := by
  classical
  unfold localEquation579H0SelectedAggregateRealIntegrand
    equation579H0RestrictedSelectedMajorant
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, dite_eq_left, ite_eq_left]
    rw [equation579UnorderedPenroseSelectedCloseProduct_eq_h0SelectedCloseProduct
      H0 H1 F hretained
        (equation579H0PaperConfigurationExtension H0 zH0)
        parameters.epsilon]
    unfold equation579H0RestrictedAmbientSeriesCoefficient
    rw [local_restrict_h0_extension H0 zH0]
  · simp [hretained]

private theorem local_selectedAggregateReal_eq_selectedMajorant_restrict
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    localEquation579H0SelectedAggregateRealIntegrand
        data H0 (restrictPaperConfiguration H0 z) =
      equation579H0RestrictedSelectedMajorant
        data H0 H0 (fun _ h ↦ h) z := by
  calc
    localEquation579H0SelectedAggregateRealIntegrand
        data H0 (restrictPaperConfiguration H0 z) =
      equation579H0RestrictedSelectedMajorant data H0 H0 (fun _ h ↦ h)
        (equation579H0PaperConfigurationExtension H0
          (restrictPaperConfiguration H0 z)) :=
      local_selectedAggregateReal_eq_selectedMajorant_extension
        data H0 (restrictPaperConfiguration H0 z)
    _ = equation579H0RestrictedSelectedMajorant
        data H0 H0 (fun _ h ↦ h) z :=
      equation579H0RestrictedSelectedMajorant_factorsThrough
        data H0 H0 (fun _ h ↦ h)
          (local_restrict_h0_extension H0
            (restrictPaperConfiguration H0 z))

private theorem local_measurable_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data) :
    Measurable (data.fA 0) := by
  have heq : data.fA 0 = fun w ↦
      (data.initialOneParticleDensity w).toReal := by
    funext w
    exact
      (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
        hinitial w).symm
  rw [heq]
  exact data.initialOneParticleDensity.measurable_toFun.ennreal_toReal

private theorem local_lintegral_ofReal_abs_fA_zero_eq_one
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data) :
    (∫⁻ w : Boltzmann.PhasePoint d,
        ENNReal.ofReal |data.fA 0 w| ∂volume) = 1 := by
  have hpoint : (fun w : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |data.fA 0 w|) =
      fun w ↦ data.initialOneParticleDensity w := by
    funext w
    rw [abs_of_nonneg]
    · exact
        (initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
          hinitial w).symm
    · rw [hinitial]
      exact data.initialOneParticleDensityReal_nonnegative w
  rw [hpoint]
  exact data.initialOneParticleDensity.lintegral_eq_one

/-- Once every literal branch is a.e. measurable, finite-sum integration is
exactly the already committed sum of branch integrals. -/
private theorem local_lintegral_selectedAggregate_eq_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (hmeas : ∀ (H1 : PaperLabelSubset s)
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}),
      AEMeasurable
        (localEquation579H0SelectedBranchIntegrand data H0 H1 F) volume) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        localEquation579H0SelectedAggregateIntegrand data H0 zH0
          ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  classical
  unfold localEquation579H0SelectedAggregateIntegrand
    equation579H0SelectedPreAbsorptionIntegralSum
  rw [MeasureTheory.lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro H1 _
    rw [MeasureTheory.lintegral_finsetSum']
    · apply Finset.sum_congr rfl
      intro F _
      unfold localEquation579H0SelectedBranchIntegrand
      by_cases hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp only [hretained, dite_eq_left]
      · simp only [hretained]
        simp
    · intro F _
      exact hmeas H1 F
  · intro H1 _
    refine (Finset.aemeasurable_sum
      (Finset.univ : Finset
        {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)})
      (fun F _ ↦ hmeas H1 F)).congr ?_
    filter_upwards [] with zH0
    simp only [Finset.sum_apply]

/-- The native corrected coverage and selected-close definitions discharge
the branch measurability premise, so the equality is unconditional. -/
private theorem local_lintegral_selectedAggregate_eq_preAbsorptionIntegralSum_native
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        localEquation579H0SelectedAggregateIntegrand data H0 zH0
          ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  apply local_lintegral_selectedAggregate_eq_preAbsorptionIntegralSum
  intro H1 F
  exact (local_measurable_h0SelectedBranchIntegrand
    data H0 H1 F).aemeasurable

/-- The existing corrected selected majorant, pulled back along the explicit
zero extension of `H0`, has exactly the committed branch-integral sum. -/
private theorem local_lintegral_ofReal_selectedMajorant_extension_eq_integralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          (equation579H0RestrictedSelectedMajorant
            data H0 H0 (fun _ h ↦ h)
              (equation579H0PaperConfigurationExtension H0 zH0)) ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          (equation579H0RestrictedSelectedMajorant
            data H0 H0 (fun _ h ↦ h)
              (equation579H0PaperConfigurationExtension H0 zH0)) ∂volume) =
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        localEquation579H0SelectedAggregateIntegrand data H0 zH0
          ∂volume := by
        apply lintegral_congr
        intro zH0
        rw [local_selectedAggregate_eq_ofReal_realAggregate,
          local_selectedAggregateReal_eq_selectedMajorant_extension]
    _ = equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      local_lintegral_selectedAggregate_eq_preAbsorptionIntegralSum_native
        data H0

/-- The canonical signed `H0` series evaluated on the same explicit local
extension is controlled by the committed selected-branch integral sum. -/
private theorem local_lintegral_abs_ambientSeries_extension_le_integralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          |equation579H0FilteredAmbientSeriesSum data H0 H0
            (equation579H0PaperConfigurationExtension H0 zH0)| ∂volume) ≤
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          |equation579H0FilteredAmbientSeriesSum data H0 H0
            (equation579H0PaperConfigurationExtension H0 zH0)| ∂volume) ≤
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          (equation579H0RestrictedSelectedMajorant
            data H0 H0 (fun _ h ↦ h)
              (equation579H0PaperConfigurationExtension H0 zH0)) ∂volume := by
        apply lintegral_mono
        intro zH0
        apply ENNReal.ofReal_le_ofReal
        exact abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
          data H0 H0 (fun _ h ↦ h)
            (equation579H0PaperConfigurationExtension H0 zH0)
    _ = equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      local_lintegral_ofReal_selectedMajorant_extension_eq_integralSum
        data H0

/-- After the equation-(3.16) normalization, the full-configuration integral
of the complement tensor times the literal local selected aggregate is exactly
the committed sum of branch integrals. -/
private theorem local_lintegral_outerTensor_mul_selectedAggregate_eq_integralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H0 : PaperLabelSubset s) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            localEquation579H0SelectedAggregateRealIntegrand data H0
              (restrictPaperConfiguration H0 z)| ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  rw [lintegral_cumulantTerm_eq H0
    (local_measurable_fA_zero hinitial)
    (local_measurable_selectedAggregateReal data H0)]
  rw [local_lintegral_ofReal_abs_fA_zero_eq_one hinitial, one_pow, mul_one]
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          |localEquation579H0SelectedAggregateRealIntegrand
            data H0 zH0| ∂volume) =
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        localEquation579H0SelectedAggregateIntegrand data H0 zH0
          ∂volume := by
        apply lintegral_congr
        intro zH0
        rw [abs_of_nonneg
          (local_selectedAggregateReal_nonnegative data H0 zH0)]
        exact (local_selectedAggregate_eq_ofReal_realAggregate
          data H0 zH0).symm
    _ = equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      local_lintegral_selectedAggregate_eq_preAbsorptionIntegralSum_native
        data H0

/-- The complete self-carrier selected majorant is measurable on the full
paper-configuration carrier.  This public seam exposes the exact fact needed
to integrate a downstream finite outer sum over targets; it requires neither
nonemptiness of `H0` nor equation (3.16). -/
theorem measurable_equation579H0RestrictedSelectedMajorant_self
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579H0RestrictedSelectedMajorant
        data H0 H0 (fun _ h ↦ h) z) := by
  have heq : (fun z : PaperConfiguration d s ↦
      equation579H0RestrictedSelectedMajorant
        data H0 H0 (fun _ h ↦ h) z) =
      fun z ↦ localEquation579H0SelectedAggregateRealIntegrand
        data H0 (restrictPaperConfiguration H0 z) := by
    funext z
    exact (local_selectedAggregateReal_eq_selectedMajorant_restrict
      data H0 z).symm
  rw [heq]
  exact (local_measurable_selectedAggregateReal data H0).comp
    (measurable_restrictPaperConfiguration H0)

/-- Representation-neutral theorem-facing form of the exact product-measure
identity.  The full-configuration selected majorant factors through `H0`, and
the initial approximation alone normalizes its complement-tensor integral to
the committed branch-integral sum. -/
theorem lintegral_fAZeroComplementTensor_mul_h0RestrictedSelectedMajorant_eq_preAbsorptionIntegralSum_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H0 : PaperLabelSubset s) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z| ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z| ∂volume) =
      ∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            localEquation579H0SelectedAggregateRealIntegrand data H0
              (restrictPaperConfiguration H0 z)| ∂volume := by
        apply lintegral_congr
        intro z
        rw [local_selectedAggregateReal_eq_selectedMajorant_restrict]
    _ = equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      local_lintegral_outerTensor_mul_selectedAggregate_eq_integralSum
        hinitial H0

/-- Compatibility form of the selected-majorant integral identity.  It uses
only the initial-value projection of the supplied equation-(3.16) package. -/
theorem lintegral_fAZeroComplementTensor_mul_h0RestrictedSelectedMajorant_eq_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z| ∂volume) =
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  exact
    lintegral_fAZeroComplementTensor_mul_h0RestrictedSelectedMajorant_eq_preAbsorptionIntegralSum_of_initialApproximation
      h316.1 H0

/-- The full-configuration complement tensor times the canonical signed
`H0` ambient series is controlled by the same selected-branch integral sum.
The comparison is pointwise before the exact product-measure split. -/
theorem lintegral_fAZeroComplementTensor_mul_abs_h0FilteredAmbientSeriesSum_le_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0FilteredAmbientSeriesSum data H0 H0 z| ∂volume) ≤
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0FilteredAmbientSeriesSum data H0 H0 z| ∂volume) ≤
      ∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            localEquation579H0SelectedAggregateRealIntegrand data H0
              (restrictPaperConfiguration H0 z)| ∂volume := by
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        rw [abs_mul, abs_mul, abs_of_nonneg
          (local_selectedAggregateReal_nonnegative data H0
            (restrictPaperConfiguration H0 z))]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |equation579H0FilteredAmbientSeriesSum data H0 H0 z| ≤
              equation579H0RestrictedSelectedMajorant
                data H0 H0 (fun _ h ↦ h) z :=
            abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
              data H0 H0 (fun _ h ↦ h) z
          _ = localEquation579H0SelectedAggregateRealIntegrand
                data H0 (restrictPaperConfiguration H0 z) :=
            (local_selectedAggregateReal_eq_selectedMajorant_restrict
              data H0 z).symm
    _ = equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      local_lintegral_outerTensor_mul_selectedAggregate_eq_integralSum
        h316.1 H0

end

end Boltzmann.Estimates
