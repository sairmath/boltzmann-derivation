module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoefficient

/-!
# Selected-edge majorant for the `H0`-filtered equation-(5.79) sum

## Source map

On printed page 55, equation (5.79) retains an independent initial-density
tensor carrier `H`, the paper external factor from `H1` to `[s] \ H1`, the
selected-close and allowed-edge Penrose factors, and the normalized tail
series.  Under the visible containments `H.1 subset H0.1` and
`H1.1 subset H0.1`, the first theorem identifies that real coefficient
exactly with the corrected `H0`-local coefficient times the `toReal` of the
remaining cross indicator from `H1` to `[s] \ H0`.

For a term retained by the canonical filter, `h0Candidate = H0` supplies the
required containment `H1.1 subset H0.1`.  Two finite triangle inequalities,
the zero-one bound on the outside cross indicator, and the pointwise bound
of the absolute exact Penrose multiplier by its selected-close product then
give a finite nonnegative majorant.  This keeps every literal `H1`, every
certified output `F`, the exact canonical filter, the selected-edge carrier,
and the same `parameters.epsilon`.

The resulting expression is the finite-algebra boundary leading from (5.79)
toward the selected factor retained in (5.82) on printed page 56.  It drops
only the outside-`H0` cross factor and the allowed-edge factors; it does not
apply the tail integral estimates (5.80)--(5.81).

## Nonclaims

The selected-close product is still evaluated on the full ambient
configuration `z`.  This module does not claim that the majorant factors
through `restrictPaperConfiguration H0`; locality of the corrected
coefficient alone does not localize that product.  No almost-everywhere
replacement by printed far factors or weighted selected-edge estimate is
used or asserted.

The tensor carrier `H` remains independent of `H0` and is related only by the
explicit subset premise.  This module does not infer a termwise statement
from an aggregate identity; identify the concrete output range with all
paper forests; construct `L1`, regroup `L1 union L2`; prove the epsilon
weights in (5.82), its complete displayed bound, estimate (5.71),
Proposition 5.18, the zero-time correlation bound, or Theorem 1.  It assumes
no equation-(3.16) bridge, ambient measurability, integrability, or
sum-integral interchange.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- With explicit `H ⊆ H0` and `H1 ⊆ H0`, the original real coefficient is
the corrected local coefficient times the remaining outside-`H0` cross
indicator, transported once to `Real`. -/
theorem equation579AmbientSeriesRealCoefficient_eq_h0Local_mul_outside
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 H1 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (hH1 : H1.1 ⊆ H0.1) (z : PaperConfiguration d s) :
    equation579AmbientSeriesRealCoefficient data H H1 z =
      equation579H0LocalAmbientSeriesRealCoefficient
          data H H0 hH H1 (restrictPaperConfiguration H0 z) *
        (equation579PaperOutsideH0CrossIndicator
          H0 H1 z parameters.epsilon).toReal := by
  classical
  unfold equation579AmbientSeriesRealCoefficient
    equation579H0LocalAmbientSeriesRealCoefficient
  simp only [hH1, dite_true]
  unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
    grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
  rw [equation579PaperExternalIndicator_eq_h0Restricted_mul_outside
    (hH1 := hH1)]
  simp only [ENNReal.toReal_mul, restrictPaperConfiguration]
  ring

/-- The corrected `H0`-local real coefficient is nonnegative, including its
zero branch for retained carriers not contained in `H0`. -/
theorem equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    0 ≤ equation579H0LocalAmbientSeriesRealCoefficient
      data H H0 hH H1 zH0 := by
  classical
  unfold equation579H0LocalAmbientSeriesRealCoefficient
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private theorem abs_equation579FixedPenroseMultiplier_le_selected
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ) (z : PaperConfiguration d s) :
    |equation579FixedPenroseMultiplier H1.1.card
        (equation579UnorderedPenrosePossibleEdges H1)
        (equation579UnorderedPenroseSpecification H1) F
        (equation579UnorderedPenroseCloseEvent z epsilon)| ≤
      ∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
        penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge) := by
  let selected : ℝ :=
    ∏ edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1,
      penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge)
  let allowed : ℝ :=
    ∏ edge ∈ penroseAllowedSet
        (equation579UnorderedPenrosePossibleEdges H1)
        ((equation579UnorderedPenroseSpecification H1).selected F.1)
        ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
      (1 - penroseEventIndicator
        (equation579UnorderedPenroseCloseEvent z epsilon edge))
  have hselected_nonneg : 0 ≤ selected := by
    unfold selected
    apply Finset.prod_nonneg
    intro edge _
    by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge <;>
      simp [penroseEventIndicator, hevent]
  have hallowed_nonneg : 0 ≤ allowed := by
    unfold allowed
    apply Finset.prod_nonneg
    intro edge _
    by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge <;>
      simp [penroseEventIndicator, hevent]
  have hallowed_le_one : allowed ≤ 1 := by
    unfold allowed
    apply Finset.prod_le_one₀
    · intro edge _
      by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge <;>
        simp [penroseEventIndicator, hevent]
    · intro edge _
      by_cases hevent : equation579UnorderedPenroseCloseEvent z epsilon edge <;>
        simp [penroseEventIndicator, hevent]
  change |(-1 : ℝ) ^ (H1.1.card +
      ((equation579UnorderedPenroseSpecification H1).selected F.1).card) *
      selected * allowed| ≤ selected
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hselected_nonneg,
    abs_of_nonneg hallowed_nonneg]
  exact mul_le_of_le_one_right hselected_nonneg hallowed_le_one

/-- The finite canonical-`H0` majorant obtained by replacing every retained
term with its corrected local coefficient times the selected-close product.
The selected factor deliberately remains a function of the full ambient
configuration. -/
noncomputable def equation579H0RestrictedSelectedMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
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
          ∏ edge ∈
              (equation579UnorderedPenroseSpecification H1).selected F.1,
            penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon edge)
      else 0

/-- Every term of the selected-close majorant is nonnegative. -/
theorem equation579H0RestrictedSelectedMajorant_nonnegative
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (z : PaperConfiguration d s) :
    0 ≤ equation579H0RestrictedSelectedMajorant
      data H H0 hH z := by
  classical
  unfold equation579H0RestrictedSelectedMajorant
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
      by_cases hevent :
          equation579UnorderedPenroseCloseEvent
            z parameters.epsilon edge <;>
        simp [penroseEventIndicator, hevent]
  · exact le_rfl

/-- The absolute value of the original exact canonical-`H0` signed ambient
sum is bounded pointwise by the corrected selected-close majorant. -/
theorem abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (z : PaperConfiguration d s) :
    |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
      equation579H0RestrictedSelectedMajorant
        data H H0 hH z := by
  classical
  unfold equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    equation579H0RestrictedSelectedMajorant
  calc
    |∑ H1, ∑ F,
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          equation579AmbientSeriesRealCoefficient data H H1 z *
            equation579FixedPenroseMultiplier H1.1.card
              (equation579UnorderedPenrosePossibleEdges H1)
              (equation579UnorderedPenroseSpecification H1) F
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon)
        else 0| ≤
      ∑ H1, |∑ F,
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          equation579AmbientSeriesRealCoefficient data H H1 z *
            equation579FixedPenroseMultiplier H1.1.card
              (equation579UnorderedPenrosePossibleEdges H1)
              (equation579UnorderedPenroseSpecification H1) F
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon)
        else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H1, ∑ F, |if
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          equation579AmbientSeriesRealCoefficient data H H1 z *
            equation579FixedPenroseMultiplier H1.1.card
              (equation579UnorderedPenrosePossibleEdges H1)
              (equation579UnorderedPenroseSpecification H1) F
              (equation579UnorderedPenroseCloseEvent
                z parameters.epsilon)
        else 0| := by
      apply Finset.sum_le_sum
      intro H1 _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H1, ∑ F,
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          equation579H0RestrictedAmbientSeriesCoefficient
              data H H0 hH H1 F z *
            ∏ edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1,
              penroseEventIndicator
                (equation579UnorderedPenroseCloseEvent
                  z parameters.epsilon edge)
        else 0 := by
      apply Finset.sum_le_sum
      intro H1 _
      apply Finset.sum_le_sum
      intro F _
      by_cases hH0 :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp only [hH0, ite_true, abs_mul]
        have hH1 := equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hH0
        rw [equation579AmbientSeriesRealCoefficient_eq_h0Local_mul_outside
          data H H0 H1 hH hH1 z]
        unfold equation579H0RestrictedAmbientSeriesCoefficient
        rw [abs_mul, abs_of_nonneg
          (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
            data H H0 hH H1 (restrictPaperConfiguration H0 z)),
          abs_of_nonneg ENNReal.toReal_nonneg]
        calc
          equation579H0LocalAmbientSeriesRealCoefficient data H H0 hH H1
                (restrictPaperConfiguration H0 z) *
              (equation579PaperOutsideH0CrossIndicator
                H0 H1 z parameters.epsilon).toReal *
              |equation579FixedPenroseMultiplier H1.1.card
                (equation579UnorderedPenrosePossibleEdges H1)
                (equation579UnorderedPenroseSpecification H1) F
                (equation579UnorderedPenroseCloseEvent
                  z parameters.epsilon)| ≤
            equation579H0LocalAmbientSeriesRealCoefficient data H H0 hH H1
                (restrictPaperConfiguration H0 z) *
              |equation579FixedPenroseMultiplier H1.1.card
                (equation579UnorderedPenrosePossibleEdges H1)
                (equation579UnorderedPenroseSpecification H1) F
                (equation579UnorderedPenroseCloseEvent
                  z parameters.epsilon)| := by
            apply mul_le_mul_of_nonneg_right
            · calc
                equation579H0LocalAmbientSeriesRealCoefficient data H H0 hH H1
                      (restrictPaperConfiguration H0 z) *
                    (equation579PaperOutsideH0CrossIndicator
                      H0 H1 z parameters.epsilon).toReal ≤
                    equation579H0LocalAmbientSeriesRealCoefficient data H H0 hH H1
                      (restrictPaperConfiguration H0 z) * 1 := by
                  apply mul_le_mul_of_nonneg_left
                  · unfold equation579PaperOutsideH0CrossIndicator
                    split_ifs <;> simp
                  · exact
                      equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
                        data H H0 hH H1 (restrictPaperConfiguration H0 z)
                _ = equation579H0LocalAmbientSeriesRealCoefficient
                      data H H0 hH H1
                        (restrictPaperConfiguration H0 z) := mul_one _
            · exact abs_nonneg _
          _ ≤ equation579H0LocalAmbientSeriesRealCoefficient data H H0 hH H1
                (restrictPaperConfiguration H0 z) *
              ∏ edge ∈
                  (equation579UnorderedPenroseSpecification H1).selected F.1,
                penroseEventIndicator
                  (equation579UnorderedPenroseCloseEvent
                    z parameters.epsilon edge) := by
            exact mul_le_mul_of_nonneg_left
              (abs_equation579FixedPenroseMultiplier_le_selected
                H1 F parameters.epsilon z)
              (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
                data H H0 hH H1 (restrictPaperConfiguration H0 z))
      · simp [hH0]

#print axioms equation579AmbientSeriesRealCoefficient_eq_h0Local_mul_outside
#print axioms equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
#print axioms equation579H0RestrictedSelectedMajorant
#print axioms equation579H0RestrictedSelectedMajorant_nonnegative
#print axioms abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant

end

end Boltzmann.Estimates
