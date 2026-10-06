module

public import Boltzmann.Estimates.Proposition518Equation580CardinalityRegroup

/-!
# Integrated cardinality slices of the equation-(5.80) candidate

On printed page 55, equation (5.80) introduces a finite candidate sum over
subsets `K` of the tail interval whose cardinality satisfies the real cutoff
`3 * upsilon * |H1| <= |K|`.  The pointwise candidate and its exact
cardinality regrouping are already frozen.  This module supplies the next
measure-theoretic representation boundary: it multiplies that candidate by a
one-particle tensor density, integrates over the exact tail nonoverlap domain
`D_n^epsilon`, and moves the two finite sums through the `lintegral`.

The fixed-subset object retains the literal non-strict close-to-`H1` factors,
the paper tail-label carrier, the exact `D_n^epsilon` restriction, and the
product density.  The first theorem identifies the complete integrated
candidate exactly with its cardinality and fixed-`K` integral slices.  The
second theorem consumes an explicit bound `B m` for every admissible
fixed-`K` integral and pays exactly `n.choose m` at cardinality `m`.

These are still honestly named candidate objects.  They are not definitions
or identifications of the full equation-(5.79) integrand: the external
retained factor, cumulant or Penrose factor, signs, retained-particle density,
and activity and partition coefficients are absent.  The fixed-`K` integral
majorant is a premise, not a conclusion.  In particular this module does not
factor selected and complementary coordinates, prove a local-mass estimate or
the corrected factor in (5.81), identify a residual `D_(n-m)` sector, or
instantiate `B`.  It performs no infinite sum--integral interchange and does
not connect these slices to (5.82), construct `H1` or its cutoff, identify
`f_A(0)` with the supplied density, or prove Proposition 5.18 or a zero-time
rate.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private theorem measurable_equation580PaperCandidateSubsetProduct
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (K : Finset (Equation580TailLabel s n)) :
    Measurable fun zTail : Boltzmann.Configuration d n ↦
      ∏ tailLabel ∈ K,
        if ∃ retainedLabel : Equation580RetainedLabel H1,
            dist
                (Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
        then (1 : ℝ≥0∞) else 0 := by
  classical
  apply Finset.measurable_prod
  intro tailLabel _htailLabel
  apply Measurable.ite
  · change MeasurableSet {zTail : Boltzmann.Configuration d n |
      ∃ retainedLabel : Equation580RetainedLabel H1,
        dist
            (Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
            (Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon}
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun retainedLabel ↦ by
      unfold Boltzmann.position
      measurability
  · exact measurable_const
  · exact measurable_const

/-- The tail integral for one fixed subset `K` in the equation-(5.80)
candidate, with the literal close factors, exact nonoverlap domain, and
supplied tensor density. -/
noncomputable def equation580PaperCandidateSubsetIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (K : Finset (Equation580TailLabel s n)) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n in
      Boltzmann.nonoverlapSet d n epsilon,
    (∏ tailLabel ∈ K,
      if ∃ retainedLabel : Equation580RetainedLabel H1,
          dist
              (Boltzmann.position
                (zTail (equation580TailLabelEquivFin s n tailLabel)))
              (Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel)) ≤ epsilon
      then (1 : ℝ≥0∞) else 0) * productDensity f₀ zTail ∂volume

/-- The complete equation-(5.80) candidate sum integrated against the
supplied tensor density on the exact tail nonoverlap domain. -/
noncomputable def equation580PaperCandidateIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n in
      Boltzmann.nonoverlapSet d n epsilon,
    equation580PaperCandidateSubsetSum H1 z zTail epsilon *
      productDensity f₀ zTail ∂volume

/-- Exact finite sum--integral interchange and cardinality decomposition of
the integrated candidate.  The real cutoff and every fixed-`K` integral are
unchanged. -/
theorem equation580PaperCandidateIntegral_eq_cardinalitySlices
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hf₀ : Measurable f₀) :
    equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        ∑ K ∈ Finset.powersetCard m
            (Finset.univ : Finset (Equation580TailLabel s n)),
          equation580PaperCandidateSubsetIntegral H1 z epsilon f₀ K := by
  classical
  unfold equation580PaperCandidateIntegral
  simp_rw [equation580PaperCandidateSubsetSum_eq_cardinalitySlices,
    Finset.sum_mul]
  rw [MeasureTheory.lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [MeasureTheory.lintegral_finsetSum]
    · rfl
    · intro K hK
      exact (measurable_equation580PaperCandidateSubsetProduct
        H1 z epsilon K).mul (measurable_productDensity hf₀)
  · intro m hm
    exact Finset.measurable_sum _ fun K _ ↦
      (measurable_equation580PaperCandidateSubsetProduct
        H1 z epsilon K).mul (measurable_productDensity hf₀)

/-- An integrated majorant `B m` for every admissible fixed-`K` slice bounds
the complete candidate integral by the exact binomially weighted cardinality
sum.  Construction of `B` remains an explicit downstream obligation. -/
theorem equation580PaperCandidateIntegral_le_cardinalityMajorant
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hf₀ : Measurable f₀) (B : ℕ → ℝ≥0∞)
    (hmajorant :
      ∀ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        ∀ K ∈ Finset.powersetCard m
            (Finset.univ : Finset (Equation580TailLabel s n)),
          equation580PaperCandidateSubsetIntegral H1 z epsilon f₀ K ≤ B m) :
    equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ ≤
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        (n.choose m : ℝ≥0∞) * B m := by
  classical
  rw [equation580PaperCandidateIntegral_eq_cardinalitySlices
    H1 z epsilon f₀ hf₀]
  apply Finset.sum_le_sum
  intro m hm
  calc
    ∑ K ∈ Finset.powersetCard m
          (Finset.univ : Finset (Equation580TailLabel s n)),
        equation580PaperCandidateSubsetIntegral H1 z epsilon f₀ K ≤
        ∑ _K ∈ Finset.powersetCard m
          (Finset.univ : Finset (Equation580TailLabel s n)), B m := by
      apply Finset.sum_le_sum
      intro K hK
      exact hmajorant m hm K hK
    _ = (n.choose m : ℝ≥0∞) * B m := by
      rw [Finset.sum_const, Finset.card_powersetCard]
      have hcard : Fintype.card (Equation580TailLabel s n) = n :=
        (Fintype.card_congr (equation580TailLabelEquivFin s n)).trans
          (Fintype.card_fin n)
      rw [Finset.card_univ, hcard]
      simp [nsmul_eq_mul]

end

end Boltzmann.Estimates
