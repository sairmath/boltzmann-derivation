module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedSelectedMajorant
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseWeightedSelectedFactor

/-!
# Weighted selected-edge majorant for the `H0`-filtered equation-(5.79) sum

## Source map

Equation (5.72) on printed page 54 defines the weighted initial-link factor
with overlapping non-strict boundary conventions.  Equations (5.77) and
(5.79) on printed page 55 retain, for every certified Penrose output, the
selected-close product.  The preceding selected-majorant module bounded the
absolute canonical-`H0` signed sum by a finite sum retaining that product.

This module replaces each selected-close product almost everywhere by the
corresponding product of `initialLinkDistanceFactor`.  The boundary convention
is an explicit dependent family: it may depend on the literal retained
carrier `H1`, the certified output `F`, and each member of that output's exact
selected-edge subtype.  The independent tensor carrier `H`, target `H0`,
visible proof `H.1 subset H0.1`, every `H1` and `F`, the canonical
`h0Candidate = H0` filter, the full ambient configuration `z`, and the same
`parameters.epsilon` are all preserved.

The fixed-output almost-everywhere comparison is lifted by nested
`Finset.eventually_all` over the two literal finite carriers.  Only then are
the nonnegative termwise inequalities passed through the two finite sums.
Thus the aggregate theorem is obtained from termwise input; no termwise fact
is inferred from an aggregate identity.  Composing with the previous
pointwise selected majorant gives the final almost-everywhere bound.  This is
an analytic boundary from (5.72), (5.77), and (5.79) toward the weighted
structure used around (5.82) on printed page 56.

## Nonclaims

The weighted product still reads the full ambient `z`; no `H0` locality or
`Function.FactorsThrough` theorem is asserted.  The existing molecule
subcarrier API requires separately supplied, well-formed molecule data,
normalized labels, a selected-link equivalence, a configuration map, and
distance equalities for each `(H1,F)`.  This module supplies none of those and
does not identify the weighted product with a `Molecule.initialLinkFactor`.

No endpoint-forest representation, restricted-coverage epsilon bound,
tail estimate (5.80)--(5.81), complete bound (5.82), `L1 union L2`
regrouping, all-forests identification, cumulant identity, estimate (5.71),
Proposition 5.18, zero-time correlation bound, or Theorem 1 is proved.  The
almost-everywhere boundary convention is not strengthened to a pointwise
statement, and no measurability, integrability, or sum-integral interchange
is introduced here.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The canonical finite majorant with each selected-close product replaced
by the weighted equation-(5.72) product on exactly the same selected-edge
subtype and with the caller's dependent equality conventions. -/
noncomputable def equation579H0RestrictedWeightedSelectedMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (boundary : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention)
    (z : PaperConfiguration d s) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579H0RestrictedAmbientSeriesCoefficient
            data H H0 hH H1 F z *
          ∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor (boundary H1 F edge) d
              parameters.epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1)
      else 0

/-- Every retained weighted term, and hence the complete finite majorant, is
nonnegative. -/
theorem equation579H0RestrictedWeightedSelectedMajorant_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (boundary : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention)
    (z : PaperConfiguration d s) :
    0 ≤ equation579H0RestrictedWeightedSelectedMajorant
      data H H0 hH boundary z := by
  classical
  unfold equation579H0RestrictedWeightedSelectedMajorant
  apply Finset.sum_nonneg
  intro H1 _
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · apply mul_nonneg
    · unfold equation579H0RestrictedAmbientSeriesCoefficient
      exact equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
        data H H0 hH H1 (restrictPaperConfiguration H0 z)
    · apply Finset.prod_nonneg
      intro edge _
      exact (initialLinkDistanceFactor_pos
        (boundary H1 F edge) parameters.epsilon_positive).le
  · exact le_rfl

/-- For any dependent family of equality conventions, the selected-close
majorant is almost everywhere bounded by the corresponding weighted
selected-edge majorant. -/
theorem
    equation579H0RestrictedSelectedMajorant_ae_le_weightedSelectedMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (boundary : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      equation579H0RestrictedSelectedMajorant data H H0 hH z ≤
        equation579H0RestrictedWeightedSelectedMajorant
          data H H0 hH boundary z := by
  classical
  have hall :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        ∀ H1 ∈ (Finset.univ : Finset (PaperLabelSubset s)),
          ∀ F ∈ (Finset.univ : Finset
            {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)}),
            (∏ edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1,
              penroseEventIndicator
                (equation579UnorderedPenroseCloseEvent
                  z parameters.epsilon edge)) ≤
              ∏ edge :
                  {edge : Equation579UnorderedPenroseEdge H1 //
                    edge ∈
                      (equation579UnorderedPenroseSpecification H1).selected
                        F.1},
                initialLinkDistanceFactor (boundary H1 F edge) d
                  parameters.epsilon
                  (equation579UnorderedPenroseEdgeDistance z edge.1) := by
    apply (Finset.eventually_all
      (Finset.univ : Finset (PaperLabelSubset s))).2
    intro H1 _
    apply (Finset.eventually_all
      (Finset.univ : Finset
        {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)})).2
    intro F _
    exact
      equation579UnorderedPenroseSelectedCloseProduct_ae_le_weightedSelectedFactor
        H1 F (boundary H1 F) parameters.epsilon_positive
  filter_upwards [hall] with z hz
  unfold equation579H0RestrictedSelectedMajorant
    equation579H0RestrictedWeightedSelectedMajorant
  apply Finset.sum_le_sum
  intro H1 _
  apply Finset.sum_le_sum
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    exact mul_le_mul_of_nonneg_left
      (hz H1 (Finset.mem_univ H1) F (Finset.mem_univ F))
      (by
        unfold equation579H0RestrictedAmbientSeriesCoefficient
        exact equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
          data H H0 hH H1 (restrictPaperConfiguration H0 z))
  · simp [hH0]

/-- The original exact canonical-`H0` signed ambient sum is almost everywhere
bounded in absolute value by the weighted selected-edge majorant. -/
theorem
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_weightedSelectedMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (boundary : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      {edge : Equation579UnorderedPenroseEdge H1 //
        edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1} →
          InitialLinkBoundaryConvention) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
        equation579H0RestrictedWeightedSelectedMajorant
          data H H0 hH boundary z := by
  filter_upwards [
    equation579H0RestrictedSelectedMajorant_ae_le_weightedSelectedMajorant
      data H H0 hH boundary] with z hz
  exact (abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
    data H H0 hH z).trans hz

#print axioms equation579H0RestrictedWeightedSelectedMajorant
#print axioms equation579H0RestrictedWeightedSelectedMajorant_nonnegative
#print axioms equation579H0RestrictedSelectedMajorant_ae_le_weightedSelectedMajorant
#print axioms abs_equation579H0FilteredAmbientSeriesSum_ae_le_weightedSelectedMajorant

end

end Boltzmann.Estimates
