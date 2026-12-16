module

public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenrosePhysicalFactors

/-!
# Canonical-H0 finite signed sum for the concrete unordered Penrose output

Printed page 55 expands the complement graph by the Penrose identity in
(5.77), regroups the result by `H0` in (5.78), and displays in (5.79) the
signed sum over retained subsets `H1` and forest outputs `L2` satisfying
`H1 union p(L2) = H0`.  The concrete unordered construction already supplies
one certified finite output range and a canonical support carrier
`h0Candidate = H1 union p(L2)`.  The physical-factor theorem identifies the
exact Boolean-complement multiplier for each fixed output almost everywhere
with the paper's signed selected-close and allowed non-strict-far products.

This module lifts that fixed-output result through the complete finite sums.
Both definitions range over every literal `H1 : PaperLabelSubset s` and every
certified output `F` of the concrete specification.  A summand is retained
exactly when its canonical `h0Candidate` equals the supplied `H0`.  An
arbitrary real-valued common coefficient is preserved term by term on the
two sides, so later callers may keep all remaining factors and dependencies
visible without changing the finite Penrose algebra.  Both sums use the same
single epsilon.

The almost-everywhere qualifier is essential.  The exact multiplier contains
the strict Boolean complement of the non-strict close event, whereas the
printed allowed factor is the non-strict far event.  They disagree at exact
contact, and positive epsilon makes the finite union of those contact sets
null rather than proving a pointwise equality.

The unordered, non-diagonal edge convention, noncanonical edge order, and
the concrete selection range remain explicit implementation choices.  This
module neither asserts that the paper selected that representation nor that
the selection range is the type of all forests.  It does not construct or
specialize the common coefficient; choose the printed tensor carrier `H`;
identify `H` with `H0` or `H1`; construct the retained tensor, external
factors, tail integrand, sector normalization, real partition normalization,
infinite particle-number sum, integrability, or summability; or prove that
the full expression factors through `z_H0`.  It constructs no `L1`, no
`L1 union L2`, and no forest without isolated vertices on `H0`.

In particular, no individual cumulant identity is assumed or derived, and no
termwise statement is inferred from an aggregate equality.  Proposition
5.18, its estimate (5.71), the complete passage through (5.80)--(5.82), the
zero-time correlation bound, and Theorem 1 remain unproved.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- The canonical-`H0`-filtered finite signed sum using the exact concrete
Penrose multiplier.  The common coefficient may later carry the retained
tensor, external factors, real partition normalization, and tail series. -/
noncomputable def
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    {d s : ℕ} (H0 : PaperLabelSubset s) (epsilon : ℝ)
    (coefficient : (H1 : PaperLabelSubset s) →
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ)
    (z : PaperConfiguration d s) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        coefficient H1 F z *
          equation579FixedPenroseMultiplier H1.1.card
            (equation579UnorderedPenrosePossibleEdges H1)
            (equation579UnorderedPenroseSpecification H1) F
            (equation579UnorderedPenroseCloseEvent z epsilon)
      else 0

/-- The same canonical-`H0`-filtered finite signed sum, now written with the
paper's selected-close and allowed non-strict-far physical factors. -/
noncomputable def
    equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
    {d s : ℕ} (H0 : PaperLabelSubset s) (epsilon : ℝ)
    (coefficient : (H1 : PaperLabelSubset s) →
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ)
    (z : PaperConfiguration d s) : ℝ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        coefficient H1 F z *
          (((-1 : ℝ) ^
              (H1.1.card +
                ((equation579UnorderedPenroseSpecification H1).selected
                  F.1).card)) *
            (∏ edge ∈
                (equation579UnorderedPenroseSpecification H1).selected F.1,
              penroseEventIndicator
                (equation579UnorderedPenroseCloseEvent z epsilon edge)) *
          ∏ edge ∈ penroseAllowedSet
              (equation579UnorderedPenrosePossibleEdges H1)
              ((equation579UnorderedPenroseSpecification H1).selected F.1)
              ((equation579UnorderedPenroseSpecification H1).forbidden F.1),
            penroseEventIndicator
              (equation579UnorderedPenrosePrintedFarEvent z epsilon edge))
      else 0

/-- The exact finite Boolean Penrose sum and the printed physical-factor sum
agree almost everywhere after the same canonical `H0` filter and with the
same arbitrary real coefficient on every `H1`/output term. -/
theorem
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum_ae_eq_printedPhysicalFactorSum
    {d s : ℕ} (H0 : PaperLabelSubset s) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (coefficient : (H1 : PaperLabelSubset s) →
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ) :
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
        H0 epsilon coefficient =ᵐ[volume]
      equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
        H0 epsilon coefficient := by
  classical
  have hall :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        ∀ H1 ∈ (Finset.univ : Finset (PaperLabelSubset s)),
          ∀ F ∈ (Finset.univ : Finset
            {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)}),
            equation579FixedPenroseMultiplier H1.1.card
                (equation579UnorderedPenrosePossibleEdges H1)
                (equation579UnorderedPenroseSpecification H1) F
                (equation579UnorderedPenroseCloseEvent z epsilon) =
              ((-1 : ℝ) ^
                  (H1.1.card +
                    ((equation579UnorderedPenroseSpecification H1).selected
                      F.1).card)) *
                (∏ edge ∈
                    (equation579UnorderedPenroseSpecification H1).selected F.1,
                  penroseEventIndicator
                    (equation579UnorderedPenroseCloseEvent z epsilon edge)) *
              ∏ edge ∈ penroseAllowedSet
                  (equation579UnorderedPenrosePossibleEdges H1)
                  ((equation579UnorderedPenroseSpecification H1).selected F.1)
                  ((equation579UnorderedPenroseSpecification H1).forbidden
                    F.1),
                penroseEventIndicator
                  (equation579UnorderedPenrosePrintedFarEvent z epsilon edge) := by
    apply (Finset.eventually_all
      (Finset.univ : Finset (PaperLabelSubset s))).2
    intro H1 _
    apply (Finset.eventually_all
      (Finset.univ : Finset
        {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)})).2
    intro F _
    exact equation579UnorderedPenroseFixedMultiplier_ae_eq_printedPhysicalFactors
      (d := d) H1 F hepsilon
  filter_upwards [hall] with z hz
  unfold equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    equation579UnorderedPenroseH0FilteredPrintedPhysicalFactorSum
  apply Finset.sum_congr rfl
  intro H1 hH1
  apply Finset.sum_congr rfl
  intro F hF
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    rw [hz H1 hH1 F hF]
  · simp only [hH0, ite_false]

end

end Boltzmann.Estimates
