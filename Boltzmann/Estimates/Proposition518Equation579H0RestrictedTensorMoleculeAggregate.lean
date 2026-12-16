module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedMoleculeAggregate

/-!
# Tensor-retaining canonical-`H0` molecule aggregate

## Source map and corrected premise

Equation (5.79) on printed page 55 keeps the tensor of `f^A(0)` over `H`
beside the grand-canonical external-and-tail coverage coefficient.  In the
final display (5.82) on printed page 56, the tensor with carrier `H0` remains
outside the finite molecule-factor sum.  A normalized probability density is
not pointwise bounded by one, so the tensor cannot be silently discarded.

The predecessor aggregate instead accepts the stronger real premise that the
entire corrected coefficient is bounded by
`epsilon ^ (upsilon * |H1|)`.  This module provides the paper-aligned
tensor-retaining alternative.  Its analytic premise bounds only the native
nonnegative `H0`-restricted coverage series by

`ENNReal.ofReal (parameters.epsilon ^
  (initialLinkUpsilon d * |H1|))`.

The independent tensor carrier `H`, target carrier `H0`, and visible proof
`H subset H0` remain explicit.  For every retained `H1 subset H0` and
local configuration `zH0`, the local corrected coefficient factors as the
native initial-density tensor transported once with `ENNReal.toReal` times
the real coverage series.  The dependency record's explicit
`initialOneParticleDensity_eq_ofReal` field makes every tensor entry finite,
and hence its finite product is finite; the supplied coverage inequality also
makes the coverage series finite.  Thus the `toReal` transport introduces no
clipping on this premise.  Identifying this initial-density tensor with the
printed `f^A(0)` tensor still requires equation (3.16), which is not assumed
here.

The named target is the local tensor evaluated at
`restrictPaperConfiguration H0 z` times the predecessor's finite sum of
actual complete molecule initial-link factors.  The pointwise theorem passes
the native coverage bound through `toReal`, applies it termwise on the exact
canonical filter branches, absorbs the same `parameters.epsilon` into each
supplied endpoint-forest molecule factor, and only then uses the two literal
finite sums.  The final signed-sum result is almost everywhere solely because
the inherited selected-close-to-weighted comparison is almost everywhere.

## Nonclaims

This module does not prove the native coverage premise, derive an equation-
(5.80) or (5.81) threshold, or import a `Main` module.  It does not bound the
initial-density tensor by one; identify `H` with `H0` or `H1`; infer a
termwise fact from an aggregate identity; construct the dependent molecule
family, selected-link bridge, boundary convention, or endpoint forest; or
identify the certified output range with all paper forests.

The coefficient remains the corrected `H0`-restricted upper-bound object,
not an equality with the original equation-(5.79) coefficient.  Moreover,
`H subset H0` is not the displayed choice `H = H0` in (5.82).  No paper
`L1`, complete `L1 union L2`, allowed-far cancellation, full signed
equation (5.79), complete displayed bound (5.82), estimate (5.71), cumulant
representation, Proposition 5.18, missing `B0` estimate, zero-time bound, or
Theorem 1 is proved.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The retained native initial-density tensor on the local `H0`
carrier, transported once to `Real`. -/
noncomputable def equation579H0LocalTensorRealFactor
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (zH0 : LabelConfiguration d H0.1) : ℝ :=
  (∏ label : {label : ℕ // label ∈ H.1},
      data.initialOneParticleDensity
        (zH0 ⟨label.1, hH label.2⟩)).toReal

/-- The tensor-retaining right-hand side keeping the local tensor
times the finite sum of actual complete molecule initial-link factors. -/
noncomputable def equation579H0TensorMoleculeInitialLinkFactorSum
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
    (z : PaperConfiguration d s) : ℝ :=
  equation579H0LocalTensorRealFactor data H H0 hH
      (restrictPaperConfiguration H0 z) *
    equation579H0RetainedMoleculeInitialLinkFactorSum
      (parameters := parameters) H0 family z

/-- Expose the exact tensor-times-coverage structure of the local
coefficient on the visible `H1 ⊆ H0` branch. -/
private theorem equation579H0LocalAmbientSeriesRealCoefficient_eq_tensor_mul_coverage
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s) (hH1 : H1.1 ⊆ H0.1)
    (zH0 : LabelConfiguration d H0.1) :
    equation579H0LocalAmbientSeriesRealCoefficient
        data H H0 hH H1 zH0 =
      equation579H0LocalTensorRealFactor data H H0 hH zH0 *
        (grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity).toReal := by
  classical
  simp only [equation579H0LocalAmbientSeriesRealCoefficient, hH1, dite_eq_left]
  rw [ENNReal.toReal_mul]
  rfl

/-- A native restricted-coverage power bound gives the corresponding
real local-coefficient bound while retaining the full tensor factor. -/
theorem equation579H0LocalAmbientSeriesRealCoefficient_le_tensor_mul_rpow_of_coverage
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s) (hH1 : H1.1 ⊆ H0.1)
    (zH0 : LabelConfiguration d H0.1)
    (hcoverage :
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    equation579H0LocalAmbientSeriesRealCoefficient
        data H H0 hH H1 zH0 ≤
      equation579H0LocalTensorRealFactor data H H0 hH zH0 *
        parameters.epsilon ^
          (initialLinkUpsilon d * (H1.1.card : ℝ)) := by
  rw [equation579H0LocalAmbientSeriesRealCoefficient_eq_tensor_mul_coverage
    data H H0 hH H1 hH1 zH0]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  calc
    (grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity).toReal ≤
        (ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcoverage
    _ = parameters.epsilon ^
          (initialLinkUpsilon d * (H1.1.card : ℝ)) :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg parameters.epsilon_positive.le _)

/-- The tensor-retaining aggregate bound keeps the local tensor
instead of assuming that a probability density is pointwise at most one. -/
theorem
    equation579H0RestrictedWeightedSelectedMajorant_le_tensor_mul_retainedMoleculeSum_of_coverage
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
    (hcoverage : ∀ (H1 : PaperLabelSubset s)
        (hH1 : H1.1 ⊆ H0.1),
        ∀ (zH0 : LabelConfiguration d H0.1),
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))))
    (z : PaperConfiguration d s) :
    equation579H0RestrictedWeightedSelectedMajorant data H H0 hH
        (equation579H0RetainedMoleculeBoundary H0 family) z ≤
      equation579H0TensorMoleculeInitialLinkFactorSum
        data H H0 hH family z := by
  classical
  unfold equation579H0RestrictedWeightedSelectedMajorant
    equation579H0TensorMoleculeInitialLinkFactorSum
    equation579H0RetainedMoleculeInitialLinkFactorSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro H1 _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    simp only [equation579H0RetainedMoleculeBoundary, hH0, dite_eq_left]
    unfold equation579H0RestrictedAmbientSeriesCoefficient
    let term := family H1 F hH0
    let hH1 : H1.1 ⊆ H0.1 :=
      equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hH0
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
    have htensor :
        0 ≤ equation579H0LocalTensorRealFactor data H H0 hH
          (restrictPaperConfiguration H0 z) :=
      ENNReal.toReal_nonneg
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
      equation579H0LocalTensorRealFactor data H H0 hH
          (restrictPaperConfiguration H0 z) *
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
        (equation579H0LocalTensorRealFactor data H H0 hH
              (restrictPaperConfiguration H0 z) *
            parameters.epsilon ^
              (initialLinkUpsilon d * (H1.1.card : ℝ))) *
          (∏ edge :
              {edge : Equation579UnorderedPenroseEdge H1 //
                edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1},
            initialLinkDistanceFactor
              (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
              parameters.epsilon
              (equation579UnorderedPenroseEdgeDistance z edge.1)) :=
        mul_le_mul_of_nonneg_right
          (equation579H0LocalAmbientSeriesRealCoefficient_le_tensor_mul_rpow_of_coverage
            data H H0 hH H1 hH1 (restrictPaperConfiguration H0 z)
              (hcoverage H1 hH1 (restrictPaperConfiguration H0 z))) hweighted
      _ = equation579H0LocalTensorRealFactor data H H0 hH
              (restrictPaperConfiguration H0 z) *
            (parameters.epsilon ^
                (initialLinkUpsilon d * (H1.1.card : ℝ)) *
              (∏ edge :
                {edge : Equation579UnorderedPenroseEdge H1 //
                  edge ∈
                    (equation579UnorderedPenroseSpecification H1).selected F.1},
                initialLinkDistanceFactor
                  (term.boundary (term.bridge.selectedEdgeEquiv edge).1) d
                  parameters.epsilon
                  (equation579UnorderedPenroseEdgeDistance z edge.1))) := by
        ring
      _ ≤ equation579H0LocalTensorRealFactor data H H0 hH
              (restrictPaperConfiguration H0 z) *
            initialLinkFactor term.moleculeWellFormed term.labels term.boundary
              parameters.epsilon (term.bridge.configurationMap z) := by
        apply mul_le_mul_of_nonneg_left _ htensor
        exact rpow_mul_weightedSelectedFactor_le_initialLinkFactor_of_endpointForest
          term.bridge term.boundary parameters.epsilon_positive
            parameters.epsilon_lt_one.le term.endpointForest z
  · simp [hH0]

/-- The original canonical signed sum inherits the tensor-retaining
molecule-factor bound almost everywhere. -/
theorem
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_coverage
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
    (hcoverage : ∀ (H1 : PaperLabelSubset s)
        (hH1 : H1.1 ⊆ H0.1),
        ∀ (zH0 : LabelConfiguration d H0.1),
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
        equation579H0TensorMoleculeInitialLinkFactorSum
          data H H0 hH family z := by
  filter_upwards [
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_weightedSelectedMajorant
      data H H0 hH
        (equation579H0RetainedMoleculeBoundary H0 family)] with z hz
  exact hz.trans
    (equation579H0RestrictedWeightedSelectedMajorant_le_tensor_mul_retainedMoleculeSum_of_coverage
      data H H0 hH family hcoverage z)


#print axioms equation579H0LocalTensorRealFactor
#print axioms equation579H0TensorMoleculeInitialLinkFactorSum
#print axioms
  equation579H0LocalAmbientSeriesRealCoefficient_le_tensor_mul_rpow_of_coverage
#print axioms
  equation579H0RestrictedWeightedSelectedMajorant_le_tensor_mul_retainedMoleculeSum_of_coverage
#print axioms
  abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_coverage

end

end Boltzmann.Estimates
