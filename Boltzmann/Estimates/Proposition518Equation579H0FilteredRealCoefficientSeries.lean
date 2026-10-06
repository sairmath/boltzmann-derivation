module

public import Boltzmann.Estimates.Proposition518Equation579FixedNRealCoefficientSummability
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseH0FilteredSignedSum

/-!
# Canonical-H0 particle-number series for the real equation-(5.79) coefficient

Equations (5.74)--(5.79) on printed page 55 first expose the grand-canonical
tail-particle-number series, expand the complement graph by the Penrose
identity, and then regroup the finite retained-subset and forest sums by the
canonical carrier `H0`.  The predecessor modules separately construct the
honest fixed-`n` real coefficient, prove its pointwise summability in `n`,
and provide the concrete canonical-`H0` finite signed algebra.  This module
joins those two exact interfaces.

For each fixed `n`, `equation579H0FilteredFixedNRealCoefficientSum`
inserts the coefficient through the explicit constant-in-output family into
the exact Boolean Penrose multiplier sum.  The tensor carrier `H` remains
independent of both `H0` and the retained carrier `H1`; the coefficient and
the multiplier use the same `parameters.epsilon`, and every term retains the
full ambient configuration `z`.

Equation (3.16) makes the fixed-`H1` coefficient series absolutely
summable.  Multiplication by each fixed concrete Penrose multiplier and the
two finite sums over `H1` and certified outputs preserve summability.
The theorem then commutes the `n`-series with those two finite sums and uses
the upstream termwise identity

`tsum_n coefficient_n = (tensor(H) * ambientCoverageSeries(H1,z)).toReal`.

This yields the exact canonical-`H0` ambient-series sum.  Applying the
existing physical-factor theorem to that same n-summed coefficient gives the
final almost-everywhere printed sum.  The AE conclusion remains necessary
because the exact Boolean complement and the printed non-strict far event
can disagree at contact.  No individual fixed-`n` fact is inferred from the
aggregate equality: summability and the ambient coefficient identity are
proved termwise first and only then lifted through the sums.

This is pointwise series algebra.  It proves no ambient measurability,
integrability, dominated convergence, or sum--integral interchange.  It does
not choose `H`, identify it with `H0` or `H1`, or prove that the full
ambient coefficient factors through `z_H0`.  The concrete unordered edge
carrier, noncanonical finite order, and certified output range are retained;
no equivalence with every paper forest is asserted.  No `L1`, complete
`L1 union L2`, full-support, or no-isolated-vertex forest is constructed.

Thus the module supplies the exact n-summed concrete canonical-`H0` signed
algebra, but not an individual cumulant representation, full paper equation
(5.79), estimate (5.71), printed (5.81), full printed (5.82), Proposition
5.18, the zero-time correlation bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false

private theorem summable_finset_sum
    {ι κ : Type*}
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index))
    (indices : Finset ι) :
    Summable (fun k ↦ ∑ index ∈ indices, term index k) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices not_mem inductionHypothesis =>
      simpa [Finset.sum_insert not_mem] using
        (summable index).add inductionHypothesis

private theorem summable_fintype_sum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index)) :
    Summable (fun k ↦ ∑ index, term index k) := by
  simpa using summable_finset_sum term summable Finset.univ

private theorem tsum_fintype_sum_eq_sum_tsum
    {ι κ : Type*} [Fintype ι]
    (term : ι → κ → ℝ)
    (summable : ∀ index, Summable (term index)) :
    (∑' k, ∑ index, term index k) =
      ∑ index, ∑' k, term index k := by
  classical
  have exchange : ∀ indices : Finset ι,
      (∑' k, ∑ index ∈ indices, term index k) =
        ∑ index ∈ indices, ∑' k, term index k := by
    intro indices
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices not_mem inductionHypothesis =>
        calc
          (∑' k, ∑ item ∈ insert index indices, term item k) =
              ∑' k, (term index k +
                ∑ item ∈ indices, term item k) := by
            apply tsum_congr
            intro k
            rw [Finset.sum_insert not_mem]
          _ = (∑' k, term index k) +
              ∑' k, ∑ item ∈ indices, term item k :=
            (summable index).tsum_add
              (summable_finset_sum term summable indices)
          _ = ∑ item ∈ insert index indices, ∑' k, term item k := by
            rw [inductionHypothesis, Finset.sum_insert not_mem]
  simpa using exchange Finset.univ

/-- The canonical `H0` finite exact-multiplier sum in one fixed tail sector,
using the honest fixed-`n` real coefficient and retaining the independent
tensor carrier `H`. -/
noncomputable def equation579H0FilteredFixedNRealCoefficientSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (n : ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    H0 parameters.epsilon
      (fun H1 _F z' ↦
        equation579FixedNRealCoefficient data H n H1 z') z

theorem summable_equation579H0FilteredFixedNRealCoefficientSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    Summable (fun n : ℕ ↦
      equation579H0FilteredFixedNRealCoefficientSum
        data H H0 n z) := by
  classical
  let term : (H1 : PaperLabelSubset s) →
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} → ℕ → ℝ :=
    fun H1 F n ↦
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579FixedNRealCoefficient data H n H1 z *
          equation579FixedPenroseMultiplier H1.1.card
            (equation579UnorderedPenrosePossibleEdges H1)
            (equation579UnorderedPenroseSpecification H1) F
            (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
      else 0
  have hterm : ∀ (H1 : PaperLabelSubset s) F,
      Summable (term H1 F) := by
    intro H1 F
    by_cases hH0 :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
    · simp only [term, hH0, ite_true]
      exact (summable_equation579FixedNRealCoefficient
        h316 H H1 z).mul_right _
    · simp only [term, hH0, ite_false, summable_zero]
  unfold equation579H0FilteredFixedNRealCoefficientSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  change Summable (fun n : ℕ ↦ ∑ H1, ∑ F, term H1 F n)
  apply summable_fintype_sum
  intro H1
  exact summable_fintype_sum (term H1) (hterm H1)

/-- Absolute convergence permits the particle-number `tsum` to commute with
both finite canonical `H1` and certified-output sums. -/
private theorem
    tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_sum_tsum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    (∑' n : ℕ,
      equation579H0FilteredFixedNRealCoefficientSum
        data H H0 n z) =
      equation579UnorderedPenroseH0FilteredFixedMultiplierSum
        H0 parameters.epsilon
          (fun H1 _F z' ↦
            ∑' n : ℕ,
              equation579FixedNRealCoefficient data H n H1 z') z := by
  classical
  let term : (H1 : PaperLabelSubset s) →
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} → ℕ → ℝ :=
    fun H1 F n ↦
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        equation579FixedNRealCoefficient data H n H1 z *
          equation579FixedPenroseMultiplier H1.1.card
            (equation579UnorderedPenrosePossibleEdges H1)
            (equation579UnorderedPenroseSpecification H1) F
            (equation579UnorderedPenroseCloseEvent z parameters.epsilon)
      else 0
  have hterm : ∀ (H1 : PaperLabelSubset s) F,
      Summable (term H1 F) := by
    intro H1 F
    by_cases hH0 :
        (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
    · simp only [term, hH0, ite_true]
      exact (summable_equation579FixedNRealCoefficient
        h316 H H1 z).mul_right _
    · simp only [term, hH0, ite_false, summable_zero]
  unfold equation579H0FilteredFixedNRealCoefficientSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  change (∑' n : ℕ, ∑ H1, ∑ F, term H1 F n) = _
  rw [tsum_fintype_sum_eq_sum_tsum
    (fun H1 n ↦ ∑ F, term H1 F n)
    (fun H1 ↦ summable_fintype_sum (term H1) (hterm H1))]
  apply Finset.sum_congr rfl
  intro H1 _
  rw [tsum_fintype_sum_eq_sum_tsum (term H1) (hterm H1)]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [term, hH0, ite_true]
    exact (summable_equation579FixedNRealCoefficient
      h316 H H1 z).tsum_mul_right _
  · simp only [term, hH0, ite_false, tsum_zero]

/-- The honest real coefficient after summing the tail particle number,
still retaining the independent tensor carrier `H` and full ambient `z`. -/
noncomputable def equation579AmbientSeriesRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H1 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ :=
  ((∏ label : {label : ℕ // label ∈ H.1},
      data.initialOneParticleDensity
        (restrictPaperConfiguration H z label)) *
    grandCanonicalWeightedEquation579PaperExternalCoverageSeries
      H1 z parameters.epsilon data.initialOneParticleDensity).toReal

noncomputable def equation579H0FilteredAmbientSeriesSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ :=
  equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    H0 parameters.epsilon
      (fun H1 _F z' ↦
        equation579AmbientSeriesRealCoefficient data H H1 z') z

noncomputable def equation579H0FilteredAmbientSeriesPrintedSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ :=
  equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
    H0 parameters.epsilon
      (fun H1 _F z' ↦
        equation579AmbientSeriesRealCoefficient data H H1 z') z

/-- The exact `n`-summed coefficient is the ambient-series coefficient for
each literal retained carrier; this is the termwise input to the finite H0
algebra, not a conclusion inferred from that algebra. -/
private theorem tsum_equation579FixedNRealCoefficient_eq_ambientCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    (∑' n : ℕ,
      equation579FixedNRealCoefficient data H n H1 z) =
      equation579AmbientSeriesRealCoefficient data H H1 z := by
  exact tsum_equation579FixedNRealCoefficient_eq_toReal_ambientSeries
    h316 H H1 z

/-- After commuting the absolutely convergent `n` series with both finite
sums, the result is exactly the canonical H0 sum with the honest ambient
series coefficient. -/
theorem tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    (∑' n : ℕ,
      equation579H0FilteredFixedNRealCoefficientSum
        data H H0 n z) =
      equation579H0FilteredAmbientSeriesSum data H H0 z := by
  rw [tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_sum_tsum
    h316 H H0 z]
  unfold equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
  apply Finset.sum_congr rfl
  intro H1 _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    rw [tsum_equation579FixedNRealCoefficient_eq_ambientCoefficient
      h316 H H1 z]
  · simp only [hH0, ite_false]

private theorem equation579H0FilteredAmbientSeriesSum_ae_eq_printed
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) :
    equation579H0FilteredAmbientSeriesSum data H H0 =ᵐ[volume]
      equation579H0FilteredAmbientSeriesPrintedSum data H H0 := by
  change
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
        H0 parameters.epsilon
          (fun H1 _F z' ↦
            equation579AmbientSeriesRealCoefficient data H H1 z') =ᵐ[volume]
      equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
        H0 parameters.epsilon
          (fun H1 _F z' ↦
            equation579AmbientSeriesRealCoefficient data H H1 z')
  exact
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum_ae_eq_printedPhysicalFactorSum
      H0 parameters.epsilon_positive
        (fun H1 _F z' ↦
          equation579AmbientSeriesRealCoefficient data H H1 z')

/-- The complete honest `n`-summed concrete H0 algebra agrees almost
everywhere with the same ambient-series coefficient multiplying the printed
physical factors. -/
theorem
    tsum_equation579H0FilteredFixedNRealCoefficientSum_ae_eq_ambientSeriesPrintedSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H0 : PaperLabelSubset s) :
    (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ,
        equation579H0FilteredFixedNRealCoefficientSum
          data H H0 n z) =ᵐ[volume]
      equation579H0FilteredAmbientSeriesPrintedSum data H H0 := by
  filter_upwards [
    equation579H0FilteredAmbientSeriesSum_ae_eq_printed
      data H H0] with z hz
  rw [tsum_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum
    h316 H H0 z]
  exact hz

end

end Boltzmann.Estimates
