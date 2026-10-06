module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedWeightedMajorant
public import Boltzmann.Estimates.Proposition518Equation579MoleculeWeightedSelectedFactor

/-!
# Aggregate the corrected `H0` majorant into actual molecule factors

## Source map

Equation (5.72) on printed page 54 defines the weighted factor on a molecule's
initial links.  Equation (5.77) on printed page 55 supplies the selected
`L2` carrier for each fixed retained subset `H1` and certified Penrose output
`F`; equation (5.79) organizes those terms by the exact condition
`H1 union p(L2) = H0`.  In the final lines after equation (5.82) on printed
page 56, the paper absorbs
`epsilon ^ (upsilon * |H1|)` times the weighted selected factor into one
complete initial-link factor.

This module performs the corresponding finite aggregation behind explicit
caller-supplied representation data.  For every `H1`, certified `F`, and proof
that the concrete `h0Candidate` equals the fixed `H0`, the caller supplies a
possibly dependent molecule, well-formedness proof, normalized labeling,
selected-link bridge, boundary convention on all molecule links, and endpoint-
forest realization.  No such data are requested for filter branches that are
zero.  The pulled-back boundary family uses an arbitrary `.near` value only on
those zero branches, where it cannot affect the majorant.

The analytic premise is separate because the corrected local coefficient is
independent of `F`: for every `H1 subset H0` and local configuration `zH0`, the
caller assumes the exact real-valued bound

```text
equation579H0LocalAmbientSeriesRealCoefficient ... H1 zH0 <=
  parameters.epsilon ^ (initialLinkUpsilon d * |H1|).
```

This is a strong supplied premise, not a consequence of the molecule family.
It is stated for the existing `Real` coefficient, including its existing
`ENNReal.toReal` behavior; no native `ENNReal` finiteness or bound is inferred.
The exact filter supplies `H1 subset H0`, and every term uses the same
`parameters.epsilon`.  The independent tensor carrier `H` is related to `H0`
only by the visible premise `H subset H0`.

The first consumer passes those termwise bounds through the two literal finite
sums and proves a pointwise inequality from the canonical corrected weighted
majorant to a finite sum of actual complete `Molecule.initialLinkFactor`
values.  The second composes this with the already-frozen close-to-weighted
comparison, so only the original signed-sum consumer is almost everywhere.
No aggregate statement is reversed to obtain a termwise fact.

## Nonclaims

The dependent molecule family, bridge, boundary, endpoint forest, and local
coefficient bound are all premises; none is constructed from the paper.  The
resulting molecule-factor sum still reads the full ambient configuration
through each supplied `bridge.configurationMap`; no `H0` factor-through,
measurability, integrability, or sum-integral theorem is asserted for it.

This module does not identify `H` with `H0` or `H1`, identify the selected
carrier with every paper `L2`, construct paper `L1` or `L1 union L2`, prove a
no-isolated or support-surjectivity statement, or identify the certified
output range with all paper forests.  It does not restore allowed-far factors
or cancellation, prove the full signed equation (5.79), the complete displayed
bound (5.82), estimate (5.71), a cumulant representation, Proposition 5.18,
the missing `B0` estimate, a zero-time bound, or Theorem 1.  Empty selected,
retained, and molecule-link carriers remain governed only by the explicit
premises and the existing finite-product conventions.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The complete caller-supplied molecule representation required for one
certified output retained by the exact canonical `H0` filter. -/
structure Equation579RetainedMoleculeTerm
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) where
  molecule : MoleculeData
  moleculeWellFormed : molecule.WellFormed
  labels : NormalizedLineLabeling molecule.incidence
  bridge : Equation579UnorderedPenroseMoleculeInitialLinkSubcarrierBridge
    (d := d) H1 F molecule moleculeWellFormed labels
  boundary : molecule.incidence.Link → InitialLinkBoundaryConvention
  endpointForest :
    Equation579MoleculeRemainingEndpointForestRealization bridge

/-- Pull back each retained molecule's link-boundary convention to the exact
selected Penrose subtype.  Filtered-out branches receive `.near`, which is
never evaluated because their complete majorant term is zero. -/
noncomputable def equation579H0RetainedMoleculeBoundary
    {d s : ℕ} (H0 : PaperLabelSubset s)
    (family : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (edge : {edge : Equation579UnorderedPenroseEdge H1 //
      edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}) :
    InitialLinkBoundaryConvention :=
  if hH0 : (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
      (equation579UnorderedPenroseSpecification H1) F = H0 then
    let term := family H1 F hH0
    term.boundary (term.bridge.selectedEdgeEquiv edge).1
  else .near

/-- The finite sum of actual complete molecule initial-link factors supplied
on exactly the branches retained by the canonical `H0` filter. -/
noncomputable def equation579H0RetainedMoleculeInitialLinkFactorSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (H0 : PaperLabelSubset s)
    (family : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F)
    (z : PaperConfiguration d s) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if hH0 :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
        let term := family H1 F hH0
        initialLinkFactor term.moleculeWellFormed term.labels term.boundary
          parameters.epsilon (term.bridge.configurationMap z)
      else 0

/-- A retained-subset bound on the corrected local coefficient turns the
canonical weighted selected majorant pointwise into a finite sum of actual
complete molecule initial-link factors. -/
theorem
    equation579H0RestrictedWeightedSelectedMajorant_le_retainedMoleculeInitialLinkFactorSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (family : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F)
    (hcoefficient : ∀ (H1 : PaperLabelSubset s), H1.1 ⊆ H0.1 →
        ∀ (zH0 : LabelConfiguration d H0.1),
      equation579H0LocalAmbientSeriesRealCoefficient
          data H H0 hH H1 zH0 ≤
        parameters.epsilon ^
          (initialLinkUpsilon d * (H1.1.card : ℝ)))
    (z : PaperConfiguration d s) :
    equation579H0RestrictedWeightedSelectedMajorant data H H0 hH
        (equation579H0RetainedMoleculeBoundary H0 family) z ≤
      equation579H0RetainedMoleculeInitialLinkFactorSum
        (parameters := parameters) H0 family z := by
  classical
  unfold equation579H0RestrictedWeightedSelectedMajorant
    equation579H0RetainedMoleculeInitialLinkFactorSum
  apply Finset.sum_le_sum
  intro H1 _
  apply Finset.sum_le_sum
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    simp only [equation579H0RetainedMoleculeBoundary, hH0, dite_eq_left]
    unfold equation579H0RestrictedAmbientSeriesCoefficient
    let term := family H1 F hH0
    have hweighted :
        0 ≤ ∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor
            (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
            parameters.epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1) := by
      apply Finset.prod_nonneg
      intro edge _
      exact (initialLinkDistanceFactor_pos
        (term.boundary (term.bridge.selectedEdgeEquiv edge).1)
        parameters.epsilon_positive).le
    change equation579H0LocalAmbientSeriesRealCoefficient
          data H H0 hH H1 (restrictPaperConfiguration H0 z) *
        (∏ edge :
            {edge : Equation579UnorderedPenroseEdge H1 //
              edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor
            (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
            parameters.epsilon
            (equation579UnorderedPenroseEdgeDistance z edge.1)) ≤
      initialLinkFactor term.moleculeWellFormed term.labels term.boundary
        parameters.epsilon (term.bridge.configurationMap z)
    calc
      equation579H0LocalAmbientSeriesRealCoefficient
            data H H0 hH H1 (restrictPaperConfiguration H0 z) *
          (∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor
              (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
              parameters.epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1)) ≤
        parameters.epsilon ^
              (initialLinkUpsilon d * (H1.1.card : ℝ)) *
          (∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor
              (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
              parameters.epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1)) :=
        mul_le_mul_of_nonneg_right
          (hcoefficient H1
            (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hH0)
            (restrictPaperConfiguration H0 z)) hweighted
      _ ≤ initialLinkFactor term.moleculeWellFormed term.labels term.boundary
            parameters.epsilon (term.bridge.configurationMap z) := by
        exact rpow_mul_weightedSelectedFactor_le_initialLinkFactor_of_endpointForest
          term.bridge term.boundary parameters.epsilon_positive
            parameters.epsilon_lt_one.le term.endpointForest z
  · simp [hH0]

/-- The original canonical signed `H0` sum inherits the same finite molecule
majorant almost everywhere; only the already-established close-to-weighted
comparison introduces the null-set qualification. -/
theorem
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_retainedMoleculeInitialLinkFactorSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (family : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F)
    (hcoefficient : ∀ (H1 : PaperLabelSubset s), H1.1 ⊆ H0.1 →
        ∀ (zH0 : LabelConfiguration d H0.1),
      equation579H0LocalAmbientSeriesRealCoefficient
          data H H0 hH H1 zH0 ≤
        parameters.epsilon ^
          (initialLinkUpsilon d * (H1.1.card : ℝ))) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
        equation579H0RetainedMoleculeInitialLinkFactorSum
          (parameters := parameters) H0 family z := by
  filter_upwards [
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_weightedSelectedMajorant
      data H H0 hH
        (equation579H0RetainedMoleculeBoundary H0 family)] with z hz
  exact hz.trans
    (equation579H0RestrictedWeightedSelectedMajorant_le_retainedMoleculeInitialLinkFactorSum
      data H H0 hH family hcoefficient z)

#print axioms
  Equation579RetainedMoleculeTerm
#print axioms
  equation579H0RetainedMoleculeBoundary
#print axioms
  equation579H0RetainedMoleculeInitialLinkFactorSum
#print axioms
  equation579H0RestrictedWeightedSelectedMajorant_le_retainedMoleculeInitialLinkFactorSum
#print axioms
  abs_equation579H0FilteredAmbientSeriesSum_ae_le_retainedMoleculeInitialLinkFactorSum

end

end Boltzmann.Estimates
