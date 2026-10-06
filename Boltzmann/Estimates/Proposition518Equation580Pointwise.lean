module

public import Boltzmann.Estimates.Proposition518Equation580PaperCarrier

/-!
# Candidate subset sum and pointwise boundary for equation (5.80)

On printed page 55, equation (5.80) sums over every
`K subset [s+1:s+n]` satisfying the real-valued cutoff

```text
3 * upsilon * |H1| <= |K|.
```

Each summand is the product of the indicators `1_{p' ~ H1}` over `p' in K`.
This module introduces an honestly named ENNReal candidate for that finite
powerset sum on the literal paper carriers frozen in
`Proposition518Equation580PaperCarrier`.  Its representation theorem exposes
the powerset, cutoff, product, and non-strict `distance <= epsilon` convention
verbatim.

The specific neighbor set selected in the prose before (5.80) has product
one.  On the nonzero support of the retained-particle nonoverlap candidate,
the packing theorem places that selected set in the admissible powerset, so
its nonnegative term is bounded by the complete sum.  The final theorem keeps
the same external candidate factor on both sides: the zero branch is then
literal, while the nonzero branch uses the packing estimate.

This is a candidate representation boundary intended for a later insertion
into a formalized nonnegative version of the page-55 argument.  No tracked
equation-(5.79) integrand or right-hand-side sum currently exists, and no
equality with such an object is asserted.  In particular, the theorem is not
the bare unconditional inequality printed as (5.80).  It does not transport
the other external factor, Penrose factor, signs, integration domain, or
density tensor; reindex the subset sum by its cardinality; or prove
(5.81)--(5.82), Proposition 5.18, or a zero-time rate.  The position-valued
interpretation remains conservative and does not resolve equation (5.73)'s
`z` versus spatial-position notation ambiguity.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private noncomputable def equation580CandidateAdmissibleTailSubsets
    (d : ℕ) (P Q : Type*) [Fintype P] [Fintype Q] :
    Finset (Finset Q) := by
  classical
  exact (Finset.univ.powerset).filter fun K ↦
    3 * Boltzmann.Molecule.initialLinkUpsilon d * (Fintype.card P : ℝ) ≤
      (K.card : ℝ)

private noncomputable def equation580CandidateTailSubsetProduct
    {d : ℕ} {P Q : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) (K : Finset Q) :
    ℝ≥0∞ := by
  classical
  exact ∏ q ∈ K,
    if ∃ p, dist (tail q) (retained p) ≤ epsilon then 1 else 0

private noncomputable def equation580CandidateSubsetSum
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) : ℝ≥0∞ :=
  ∑ K ∈ equation580CandidateAdmissibleTailSubsets d P Q,
    equation580CandidateTailSubsetProduct retained tail epsilon K

/-- Honest ENNReal candidate for the right-hand finite subset sum in (5.80),
on the literal paper carriers `H1` and `[s+1:s+n]`. -/
noncomputable def equation580PaperCandidateSubsetSum
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) : ℝ≥0∞ :=
  equation580CandidateSubsetSum
    (fun retainedLabel : Equation580RetainedLabel H1 ↦
      Boltzmann.position (restrictPaperConfiguration H1 z retainedLabel))
    (fun tailLabel : Equation580TailLabel s n ↦
      Boltzmann.position
        (zTail (equation580TailLabelEquivFin s n tailLabel)))
    epsilon

/-- Exact representation bridge for the candidate RHS: all subsets of the
literal tail interval whose cardinality satisfies the printed real cutoff,
with the non-strict candidate product from equation (5.73). -/
theorem equation580PaperCandidateSubsetSum_eq
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    equation580PaperCandidateSubsetSum H1 z zTail epsilon =
      ∑ K ∈
          ((Finset.univ : Finset (Equation580TailLabel s n)).powerset.filter
            fun K ↦
              3 * Boltzmann.Molecule.initialLinkUpsilon d *
                  (H1.1.card : ℝ) ≤ (K.card : ℝ)),
        ∏ tailLabel ∈ K,
          if ∃ retainedLabel : Equation580RetainedLabel H1,
              dist
                  (Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                  (Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel)) ≤
                epsilon
          then (1 : ℝ≥0∞) else 0 := by
  classical
  simp [equation580PaperCandidateSubsetSum,
    equation580CandidateSubsetSum,
    equation580CandidateAdmissibleTailSubsets,
    equation580CandidateTailSubsetProduct]

private theorem equation580CandidateTailSubsetProduct_neighborSet_eq_one
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) :
    equation580CandidateTailSubsetProduct retained tail epsilon
        (retainedTailNeighborSet retained tail epsilon) = 1 := by
  classical
  apply Finset.prod_eq_one
  intro q hq
  have hneighbor : ∃ p, dist (retained p) (tail q) ≤ epsilon := by
    simpa [retainedTailNeighborSet] using hq
  have hneighbor' : ∃ p, dist (tail q) (retained p) ≤ epsilon := by
    rcases hneighbor with ⟨p, hp⟩
    exact ⟨p, by simpa [dist_comm] using hp⟩
  simp [hneighbor']

/-- For the specific paper neighbor set selected before (5.80), every
right-hand candidate factor is one, hence the whole product is one. -/
theorem equation580PaperNeighborSet_candidateProduct_eq_one
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (∏ tailLabel ∈ equation580PaperNeighborSet H1 z zTail epsilon,
      if ∃ retainedLabel : Equation580RetainedLabel H1,
          dist
              (Boltzmann.position
                (zTail (equation580TailLabelEquivFin s n tailLabel)))
              (Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
      then (1 : ℝ≥0∞) else 0) = 1 := by
  classical
  apply Finset.prod_eq_one
  intro tailLabel htailLabel
  have hneighbor :
      ∃ retainedLabel : Equation580RetainedLabel H1,
        dist
            (Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
            (Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel))) ≤
          epsilon := by
    simp only [equation580PaperNeighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at htailLabel
    change
      ∃ retainedLabel : Equation580RetainedLabel H1,
        dist
            (Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
            (Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel))) ≤
          epsilon at htailLabel
    exact htailLabel
  have hneighbor' :
      ∃ retainedLabel : Equation580RetainedLabel H1,
        dist
            (Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
            (Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) ≤
          epsilon := by
    rcases hneighbor with ⟨retainedLabel, hretainedLabel⟩
    exact ⟨retainedLabel, by simpa [dist_comm] using hretainedLabel⟩
  simp [hneighbor']

private theorem one_le_equation580CandidateSubsetSum_of_neighborSet_card
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ)
    (hcard :
      3 * Boltzmann.Molecule.initialLinkUpsilon d * (Fintype.card P : ℝ) ≤
        ((retainedTailNeighborSet retained tail epsilon).card : ℝ)) :
    1 ≤ equation580CandidateSubsetSum retained tail epsilon := by
  classical
  have hmem :
      retainedTailNeighborSet retained tail epsilon ∈
        equation580CandidateAdmissibleTailSubsets d P Q := by
    simp [equation580CandidateAdmissibleTailSubsets, hcard]
  rw [equation580CandidateSubsetSum]
  calc
    1 = equation580CandidateTailSubsetProduct retained tail epsilon
        (retainedTailNeighborSet retained tail epsilon) :=
      (equation580CandidateTailSubsetProduct_neighborSet_eq_one
        retained tail epsilon).symm
    _ ≤ ∑ K ∈ equation580CandidateAdmissibleTailSubsets d P Q,
        equation580CandidateTailSubsetProduct retained tail epsilon K :=
      Finset.single_le_sum (fun _K _hK ↦ bot_le) hmem

private theorem
    retainedTailCoverageIndicator_le_equation580CandidateSubsetSum_of_nonoverlap
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hnonoverlap :
      retainedPairwiseNonoverlapIndicator retained epsilon ≠ 0) :
    retainedTailCoverageIndicator retained tail epsilon ≤
      equation580CandidateSubsetSum retained tail epsilon := by
  by_cases hcoverage :
      retainedTailCoverageIndicator retained tail epsilon = 0
  · simp [hcoverage]
  · have hcard :=
      three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card_of_support
        hd retained tail hepsilon hnonoverlap hcoverage
    have hsum := one_le_equation580CandidateSubsetSum_of_neighborSet_card
      retained tail epsilon hcard
    have hcovered :=
      (retainedTailCoverageIndicator_ne_zero_iff
        retained tail epsilon).mp hcoverage
    have hcoverageOne :
        retainedTailCoverageIndicator retained tail epsilon = 1 := by
      classical
      simp [retainedTailCoverageIndicator, hcovered]
    simpa [hcoverageOne] using hsum

private theorem
    retainedNonoverlap_mul_coverage_le_mul_equation580CandidateSubsetSum
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    retainedPairwiseNonoverlapIndicator retained epsilon *
        retainedTailCoverageIndicator retained tail epsilon ≤
      retainedPairwiseNonoverlapIndicator retained epsilon *
        equation580CandidateSubsetSum retained tail epsilon := by
  by_cases hnonoverlap :
      retainedPairwiseNonoverlapIndicator retained epsilon = 0
  · simp [hnonoverlap]
  · exact mul_le_mul_right
      (retainedTailCoverageIndicator_le_equation580CandidateSubsetSum_of_nonoverlap
        hd retained tail hepsilon hnonoverlap)
      (retainedPairwiseNonoverlapIndicator retained epsilon)

/-- Candidate external-support-aware pointwise inequality on the literal
paper carriers.  The external factor is retained on both sides; this is
intended for a later connection to the page-55 integrand, not asserted as an
identity with a tracked equation-(5.79) object. -/
theorem equation580PaperCandidateSubsetSum_pointwise_of_external_nonoverlap
    {d s n : ℕ} (hd : 0 < d) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (zTail : Boltzmann.Configuration d n)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) epsilon *
        retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon ≤
      retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) epsilon *
        equation580PaperCandidateSubsetSum H1 z zTail epsilon := by
  exact retainedNonoverlap_mul_coverage_le_mul_equation580CandidateSubsetSum
    hd
      (fun retainedLabel : Equation580RetainedLabel H1 ↦
        Boltzmann.position
          (restrictPaperConfiguration H1 z retainedLabel))
      (fun tailLabel : Equation580TailLabel s n ↦
        Boltzmann.position
          (zTail (equation580TailLabelEquivFin s n tailLabel)))
      hepsilon

end

end Boltzmann.Estimates
