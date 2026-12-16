module

public import Boltzmann.Main.Proposition518Equation579PenroseFiberCumulantRepresentationBoundary
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Exact layer-zero aggregate algebra around equation (5.79)

## Source map

The initial-value clause of equation (3.16) on printed page 34 identifies
`f^A(0)` with the normalized initial one-particle density.  On printed page
55, equation (5.75) separates the visible-particle tensor from the tail
series, equation (5.76) introduces the retained subset `H1`, equation (5.77)
applies the Penrose expansion on the complement of `H1`, and equations
(5.78)--(5.79) regroup the result by `H0 = H1 union p(L2)`.

This module records the finite algebra of that regrouping without assuming a
representation for any individual cumulant.  The first aggregate sums the
existing raw Penrose-fiber graph expression over every
`H0 : PaperLabelSubset s`, including the empty carrier.  Exact fiber
factorization gives the self-`H0` ambient-series aggregate.  Under only the
initial-value clause of equation (3.16), the complementary tensor times the
self-`H0` density tensor is the full `[s]` tensor, so the finite outer sum
removes the literal
`h0Candidate = H0` filter.  Every `H1`, every certified output, and the same
`parameters.epsilon` remain visible.  Finally, equation (5.23), printed page
43, sums the certified Penrose outputs to the complement-edge
inclusion-exclusion product used in (5.77).

The representation-neutral equality below consumes only
`Proposition325InitialApproximation`.  The established equation-(3.16)
statement retains its exact signature and passes only `h316.1` forward.  The
three lexical imports directly own the Penrose-fiber boundary, the exact
initial-density rewrite, and the neutral premise type.  No full
representation package is reconstructed or reversed.

All equalities here are pointwise finite algebra and are total in `s`; no
paper cardinality cap is needed.  The exact Boolean multiplier uses the
complement of the non-strict close event, hence the strict far convention.
It need not agree pointwise with the printed non-strict far factor at exact
contact.

## Scope and nonclaims

The module does not prove the remaining equation-(5.76) reconstruction of
complete head/head and head/tail nonoverlap, commute the finite `H1` sum
through the particle-number series or tail integrals, or identify the result
with an initial-sector, correlation, or truncated-correlation series.  Such
a source bridge also has to use the supplied initial law and handle contact
boundaries almost everywhere.

No declaration assumes or concludes `RepresentationAt`, a factor-through or
locality property, equality of an individual `H0` summand, or any inference
from an aggregate equality to its terms.  The complete outer sum does not
impose a separate empty-cumulant normalization.  This module proves neither
the full printed equation (5.79), equations (5.81) or (5.82), Proposition
5.18, a zero-time estimate or rate, a `B0` estimate, nor Theorem 1.  It also
makes no claim that the concrete certified range is the paper's type of all
forests.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The complete finite `H0` aggregate of the raw Penrose-fiber graph sums.
The sum ranges over all subsets, including the empty carrier. -/
noncomputable def equation579LayerZeroRawPenroseAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H0 : PaperLabelSubset s,
    oneParticleTensorComplement (data.fA 0) H0.1 z *
      equation579H0FilteredPenroseFiberGraphSum data H0 z

/-- The complete aggregate after exact Penrose-fiber factorization, with the
ambient coefficient's tensor carrier chosen to be the summed `H0`. -/
noncomputable def equation579LayerZeroSelfAmbientSeriesAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H0 : PaperLabelSubset s,
    oneParticleTensorComplement (data.fA 0) H0.1 z *
      equation579H0FilteredAmbientSeriesSum data H0 H0 z

/-- The exact Boolean aggregate after removing the outer `H0` filter.  Every
`H1` and every certified Penrose output remain explicit. -/
noncomputable def equation579LayerZeroUnfilteredPenroseAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      (oneParticleTensorComplement (data.fA 0) ∅ z *
        (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity).toReal) *
        equation579FixedPenroseMultiplier H1.1.card
          (equation579UnorderedPenrosePossibleEdges H1)
          (equation579UnorderedPenroseSpecification H1) F
          (equation579UnorderedPenroseCloseEvent z parameters.epsilon)

/-- The remaining finite `H1` inclusion-exclusion expression after equation
(5.23) has summed the certified Penrose outputs. -/
noncomputable def equation579LayerZeroInclusionExclusionAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H1 : PaperLabelSubset s,
    (oneParticleTensorComplement (data.fA 0) ∅ z *
      (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
        H1 z parameters.epsilon data.initialOneParticleDensity).toReal) *
      ((-1 : ℝ) ^ H1.1.card *
        ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
          (1 - penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent
              z parameters.epsilon edge)))

private theorem oneParticleTensorComplement_mul_retainedTensor_eq_full
    {d s : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    oneParticleTensorComplement f H0.1 z *
        (∏ label : {label : ℕ // label ∈ H0.1},
          f (restrictPaperConfiguration H0 z label)) =
      oneParticleTensorComplement f ∅ z := by
  classical
  let labelEquiv :
      {label : PaperParticleLabel s // label.1 ∈ H0.1} ≃
        {label : ℕ // label ∈ H0.1} :=
    { toFun := fun label ↦ ⟨label.1.1, label.2⟩
      invFun := fun label ↦
        ⟨⟨label.1, (Finset.mem_powerset.mp H0.2) label.2⟩, label.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomplement :
      oneParticleTensorComplement f H0.1 z =
        ∏ label : {label : PaperParticleLabel s // label.1 ∉ H0.1},
          f (z label.1) := by
    unfold oneParticleTensorComplement
    rw [← Fintype.prod_subtype_mul_prod_subtype
      (fun label : PaperParticleLabel s ↦ label.1 ∈ H0.1)
      (fun label ↦ if label.1 ∈ H0.1 then 1 else f (z label))]
    have hinside :
        (∏ label : {label : PaperParticleLabel s // label.1 ∈ H0.1},
          (if label.1.1 ∈ H0.1 then (1 : ℝ) else f (z label.1))) = 1 :=
      Finset.prod_eq_one fun label _ ↦ by simp [label.2]
    have houtside :
        (∏ label : {label : PaperParticleLabel s // label.1 ∉ H0.1},
          (if label.1.1 ∈ H0.1 then (1 : ℝ) else f (z label.1))) =
          ∏ label : {label : PaperParticleLabel s // label.1 ∉ H0.1},
            f (z label.1) :=
      Finset.prod_congr rfl fun label _ ↦ by simp [label.2]
    rw [hinside, houtside, one_mul]
  rw [hcomplement]
  change
    (∏ label : {label : PaperParticleLabel s // label.1 ∉ H0.1},
        f (z label.1)) *
        (∏ label : {label : ℕ // label ∈ H0.1},
          f (restrictPaperConfiguration H0 z label)) =
      ∏ label : PaperParticleLabel s, f (z label)
  have hinside :
      (∏ label : {label : ℕ // label ∈ H0.1},
          f (restrictPaperConfiguration H0 z label)) =
        ∏ label : {label : PaperParticleLabel s // label.1 ∈ H0.1},
          f (z label.1) := by
    rw [← Equiv.prod_comp labelEquiv
      (fun label : {label : ℕ // label ∈ H0.1} ↦
        f (restrictPaperConfiguration H0 z label))]
    rfl
  rw [hinside, mul_comm]
  simpa using
    (Fintype.prod_subtype_mul_prod_subtype
      (fun label : PaperParticleLabel s ↦ label.1 ∈ H0.1)
      (fun label ↦ f (z label)))

private theorem
    oneParticleTensorComplement_mul_ambientSeriesCoefficient_eq_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H0 H1 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    oneParticleTensorComplement (data.fA 0) H0.1 z *
        equation579AmbientSeriesRealCoefficient data H0 H1 z =
      oneParticleTensorComplement (data.fA 0) ∅ z *
        (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity).toReal := by
  classical
  unfold equation579AmbientSeriesRealCoefficient
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  have htensor :
      (∏ label : {label : ℕ // label ∈ H0.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H0 z label)).toReal) =
        ∏ label : {label : ℕ // label ∈ H0.1},
          data.fA 0 (restrictPaperConfiguration H0 z label) := by
    apply Finset.prod_congr rfl
    intro label _
    exact
      initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
        hinitial _
  rw [htensor]
  calc
    oneParticleTensorComplement (data.fA 0) H0.1 z *
          ((∏ label : {label : ℕ // label ∈ H0.1},
              data.fA 0 (restrictPaperConfiguration H0 z label)) *
            (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
              H1 z parameters.epsilon
                data.initialOneParticleDensity).toReal) =
        (oneParticleTensorComplement (data.fA 0) H0.1 z *
          (∏ label : {label : ℕ // label ∈ H0.1},
            data.fA 0 (restrictPaperConfiguration H0 z label))) *
          (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
            H1 z parameters.epsilon
              data.initialOneParticleDensity).toReal := by ring
    _ = _ := by
      rw [oneParticleTensorComplement_mul_retainedTensor_eq_full]

private theorem sum_equation579FixedPenroseMultiplier_eq_inclusionExclusion
    {d s : ℕ} {parameters : Proposition325Parameters}
    (H1 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)},
      equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z parameters.epsilon)) =
      (-1 : ℝ) ^ H1.1.card *
        ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
          (1 - penroseEventIndicator
            (equation579UnorderedPenroseCloseEvent
              z parameters.epsilon edge)) := by
  classical
  let E := equation579UnorderedPenrosePossibleEdges H1
  let specification := equation579UnorderedPenroseSpecification H1
  let event : Equation579UnorderedPenroseEdge H1 → ℝ :=
    fun edge ↦ penroseEventIndicator
      (equation579UnorderedPenroseCloseEvent z parameters.epsilon edge)
  have h523 :=
    PenroseMapSpecification.equation523_groupedPenroseExpansion
      E specification event
  calc
    (∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ specification.range E},
        equation579FixedPenroseMultiplier H1.1.card E specification F
          (equation579UnorderedPenroseCloseEvent z parameters.epsilon)) =
        (-1 : ℝ) ^ H1.1.card *
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ specification.range E},
            (((-1 : ℝ) ^ (specification.selected F.1).card *
                ∏ edge ∈ specification.selected F.1, event edge) *
              ∏ edge ∈ penroseAllowedSet E
                  (specification.selected F.1)
                  (specification.forbidden F.1),
                (1 - event edge)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      unfold equation579FixedPenroseMultiplier event
      rw [pow_add]
      ring
    _ = (-1 : ℝ) ^ H1.1.card *
          ∑ F ∈ specification.range E,
            (((-1 : ℝ) ^ (specification.selected F).card *
                ∏ edge ∈ specification.selected F, event edge) *
              ∏ edge ∈ penroseAllowedSet E
                  (specification.selected F)
                  (specification.forbidden F),
                (1 - event edge)) := by
      congr 1
      exact (Finset.sum_subtype
        (p := fun F : Equation579UnorderedPenroseForest H1 ↦
          F ∈ specification.range E)
        (specification.range E) (by simp)
        (fun F ↦
          (((-1 : ℝ) ^ (specification.selected F).card *
              ∏ edge ∈ specification.selected F, event edge) *
            ∏ edge ∈ penroseAllowedSet E
                (specification.selected F) (specification.forbidden F),
              (1 - event edge)))).symm
    _ = (-1 : ℝ) ^ H1.1.card *
          ∏ edge ∈ E, (1 - event edge) := by rw [h523]
    _ = _ := rfl

/-- Exact fiber factorization transports pointwise through the complete
finite outer sum, including its empty-`H0` summand. -/
theorem equation579LayerZeroRawPenroseAggregate_eq_selfAmbient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) :
    equation579LayerZeroRawPenroseAggregate data z =
      equation579LayerZeroSelfAmbientSeriesAggregate data z := by
  classical
  apply Finset.sum_congr rfl
  intro H0 _
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum]

/-- The initial-value clause of equation (3.16) alone removes the complete
outer `H0` filter.  The candidate may be empty, and every literal finite
carrier and the ambient configuration remain unchanged. -/
theorem
    equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (z : PaperConfiguration d s) :
    equation579LayerZeroSelfAmbientSeriesAggregate data z =
      equation579LayerZeroUnfilteredPenroseAggregate data z := by
  classical
  unfold equation579LayerZeroSelfAmbientSeriesAggregate
    equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    equation579LayerZeroUnfilteredPenroseAggregate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  let candidate : PaperLabelSubset s :=
    (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F
  rw [Finset.sum_eq_single candidate]
  · simp only [candidate, ite_true]
    conv_lhs => rw [← mul_assoc]
    rw [oneParticleTensorComplement_mul_ambientSeriesCoefficient_eq_full
      hinitial
        ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F)
        H1 z]
  · intro H0 _ hne
    have hcandidate : candidate ≠ H0 := Ne.symm hne
    simp [candidate, hcandidate]
  · simp

/-- The initial-value clause of equation (3.16) removes the complete outer
`H0` filter pointwise.  The unique candidate may be empty; no term is erased
or treated separately. -/
theorem equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (z : PaperConfiguration d s) :
    equation579LayerZeroSelfAmbientSeriesAggregate data z =
      equation579LayerZeroUnfilteredPenroseAggregate data z := by
  exact
    equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered_of_initialApproximation
      h316.1 z

/-- Equation (5.23) sums the certified Penrose outputs exactly to the
complement-edge inclusion-exclusion product in equation (5.77). -/
theorem equation579LayerZeroUnfilteredPenroseAggregate_eq_inclusionExclusion
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : PaperConfiguration d s) :
    equation579LayerZeroUnfilteredPenroseAggregate data z =
      equation579LayerZeroInclusionExclusionAggregate data z := by
  classical
  unfold equation579LayerZeroUnfilteredPenroseAggregate
    equation579LayerZeroInclusionExclusionAggregate
  apply Finset.sum_congr rfl
  intro H1 _
  rw [← Finset.mul_sum]
  rw [sum_equation579FixedPenroseMultiplier_eq_inclusionExclusion]

end

end Boltzmann.Main
