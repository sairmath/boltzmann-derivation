module

public import Boltzmann.Estimates.Proposition518Equation580IntegratedCardinality

/-!
# Ambient coverage boundary around equation (5.79)

Printed page 55 displays, around equation (5.79), two factors which depend on
the retained configuration: retained particles are mutually nonoverlapping,
and retained particles do not interact with the complementary labels in
`[s] \ H1`.  Equation (5.80) then majorizes the retained-to-tail coverage
product by a finite subset candidate.  This module freezes that safe part of
the passage on the literal paper carriers.

The cross factor is deliberately a function of the full ambient
configuration `z_s`.  This is important: if a later Penrose graph has
isolated complementary vertices, the printed cross factor can depend on
coordinates outside `H0 = H1 union p(L2)`.  We therefore do not package it as
an `E_H(0, z_H0)` object.  The complete public series keeps the two external
zero-one factors outside the partition-normalized particle-number sum, in the
same order as the paper, and keeps the exact nonoverlap domain and coverage
product inside every sector.

The theorem only applies the existing support-aware equation-(5.80)
pointwise inequality, passes it through the tail integral and nonnegative
grand-canonical weights, and drops a zero-one external factor.  It performs no
sum--integral interchange and assumes neither summability nor finiteness.

This is an ambient candidate boundary, not an identification with the full
equation-(5.79) integrand.  It does not construct `H0`, a Penrose map or
forest `L2`, a sign, an initial cumulant, or the retained tensor factor.  It
does not resolve the printed non-strict contact convention or the `z` versus
position notation, identify `f^A(0)` with an initial density, sum forest
terms, prove Proposition 5.18, or produce a zero-time correlation estimate.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical Metric MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The printed cross factor `1_{H1 not~ ([s] \ H1)}` on the literal
one-based paper carriers.  It uses the conservative position-valued and
non-strict far convention already used by the equation-(5.80) candidate. -/
noncomputable def equation579PaperRetainedComplementNonoverlapIndicator
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ (p : Equation580RetainedLabel H1)
      (q : PaperComplementLabel s H1.1),
      epsilon ≤ dist
        (Boltzmann.position (restrictPaperConfiguration H1 z p))
        (Boltzmann.position (z ⟨q.1, q.2.1⟩)) then 1 else 0

/-- The product of the retained-pairwise and retained-to-complement external
zero-one factors displayed around equation (5.79). -/
noncomputable def equation579PaperExternalIndicator
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) : ℝ≥0∞ :=
  retainedPairwiseNonoverlapIndicator
      (fun p : Equation580RetainedLabel H1 ↦
        Boltzmann.position (restrictPaperConfiguration H1 z p)) epsilon *
    equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon

private theorem equation579PaperExternalIndicator_le_one
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    equation579PaperExternalIndicator H1 z epsilon ≤ 1 := by
  classical
  unfold equation579PaperExternalIndicator
  unfold retainedPairwiseNonoverlapIndicator
  unfold equation579PaperRetainedComplementNonoverlapIndicator
  split_ifs <;> simp

private noncomputable def equation579PaperExternalCandidateIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  equation579PaperExternalIndicator H1 z epsilon *
    equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀

private theorem equation579PaperExternalCandidateIntegral_le
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    equation579PaperExternalCandidateIntegral
        (n := n) H1 z epsilon f₀ ≤
      equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ := by
  unfold equation579PaperExternalCandidateIntegral
  calc
    equation579PaperExternalIndicator H1 z epsilon *
          equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ ≤
        1 * equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ :=
      mul_le_mul_left
        (equation579PaperExternalIndicator_le_one H1 z epsilon) _
    _ = _ := one_mul _

private noncomputable def equation579PaperExternalCoverageIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n in
      Boltzmann.nonoverlapSet d n epsilon,
    equation579PaperExternalIndicator H1 z epsilon *
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity f₀ zTail ∂volume

private theorem equation579PaperExternalCoverageIntegral_le
    {d s n : ℕ} (hd : 0 < d) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    equation579PaperExternalCoverageIntegral (n := n) H1 z epsilon f₀ ≤
      equation579PaperExternalCandidateIntegral
        (n := n) H1 z epsilon f₀ := by
  have hexternal : equation579PaperExternalIndicator H1 z epsilon ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (equation579PaperExternalIndicator_le_one H1 z epsilon)
  unfold equation579PaperExternalCoverageIntegral
  unfold equation579PaperExternalCandidateIntegral
  unfold equation580PaperCandidateIntegral
  rw [← lintegral_const_mul'
    (equation579PaperExternalIndicator H1 z epsilon) _ hexternal]
  apply lintegral_mono
  intro zTail
  suffices hpoint :
      equation579PaperExternalIndicator H1 z epsilon *
          retainedTailCoverageIndicator
            (fun retainedLabel : Equation580RetainedLabel H1 ↦
              Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel))
            (fun tailLabel : Equation580TailLabel s n ↦
              Boltzmann.position
                (zTail (equation580TailLabelEquivFin s n tailLabel)))
            epsilon ≤
        equation579PaperExternalIndicator H1 z epsilon *
          equation580PaperCandidateSubsetSum H1 z zTail epsilon by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_right hpoint (productDensity f₀ zTail)
  unfold equation579PaperExternalIndicator
  calc
    (retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) epsilon *
        equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon) *
        retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon =
        equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon *
          (retainedPairwiseNonoverlapIndicator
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
              epsilon) := by ac_rfl
    _ ≤ equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon *
          (retainedPairwiseNonoverlapIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) epsilon *
            equation580PaperCandidateSubsetSum H1 z zTail epsilon) := by
      apply mul_le_mul_right
      exact equation580PaperCandidateSubsetSum_pointwise_of_external_nonoverlap
        hd H1 z zTail hepsilon
    _ = (retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel)) epsilon *
        equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon) *
        equation580PaperCandidateSubsetSum H1 z zTail epsilon := by ac_rfl

/-- The grand-canonical expression carrying the two ambient equation-(5.79)
external factors and, in every sector, the original retained-to-tail coverage
product.  The factors are kept outside the complete weighted series. -/
noncomputable def grandCanonicalWeightedEquation579PaperExternalCoverageSeries
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d) : ℝ≥0∞ :=
  equation579PaperExternalIndicator H1 z epsilon *
    ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
      ∑' n : ℕ, inverseFactorial n *
        (boltzmannGradActivity d epsilon ^ n *
          ∫⁻ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            retainedTailCoverageIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel))
              (fun tailLabel : Equation580TailLabel s n ↦
                Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
              epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume))

/-- The ambient external-and-coverage series is bounded by the complete
integrated equation-(5.80) candidate series with exactly the same weights. -/
theorem
    grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_equation580PaperCandidateSeries
    {d s : ℕ} (hd : 0 < d) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) :
    grandCanonicalWeightedEquation579PaperExternalCoverageSeries
        H1 z epsilon f₀ ≤
      (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' n : ℕ, inverseFactorial n *
          (boltzmannGradActivity d epsilon ^ n *
            equation580PaperCandidateIntegral
              (n := n) H1 z epsilon (fun w ↦ f₀ w))) := by
  have hexternal : equation579PaperExternalIndicator H1 z epsilon ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (equation579PaperExternalIndicator_le_one H1 z epsilon)
  have hsector : ∀ n : ℕ,
      equation579PaperExternalIndicator H1 z epsilon *
          (∫⁻ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            retainedTailCoverageIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel))
              (fun tailLabel : Equation580TailLabel s n ↦
                Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
              epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume) =
        equation579PaperExternalCoverageIntegral
          (n := n) H1 z epsilon (fun w ↦ f₀ w) := by
    intro n
    unfold equation579PaperExternalCoverageIntegral
    rw [← lintegral_const_mul'
      (equation579PaperExternalIndicator H1 z epsilon) _ hexternal]
    apply lintegral_congr
    intro zTail
    rw [mul_assoc]
  unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
  calc
    equation579PaperExternalIndicator H1 z epsilon *
          ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d epsilon ^ n *
                ∫⁻ zTail : Boltzmann.Configuration d n in
                    Boltzmann.nonoverlapSet d n epsilon,
                  retainedTailCoverageIndicator
                    (fun retainedLabel : Equation580RetainedLabel H1 ↦
                      Boltzmann.position
                        (restrictPaperConfiguration H1 z retainedLabel))
                    (fun tailLabel : Equation580TailLabel s n ↦
                      Boltzmann.position
                        (zTail
                          (equation580TailLabelEquivFin s n tailLabel)))
                    epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume)) =
        (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (equation579PaperExternalIndicator H1 z epsilon *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d epsilon ^ n *
                ∫⁻ zTail : Boltzmann.Configuration d n in
                    Boltzmann.nonoverlapSet d n epsilon,
                  retainedTailCoverageIndicator
                    (fun retainedLabel : Equation580RetainedLabel H1 ↦
                      Boltzmann.position
                        (restrictPaperConfiguration H1 z retainedLabel))
                    (fun tailLabel : Equation580TailLabel s n ↦
                      Boltzmann.position
                        (zTail
                          (equation580TailLabelEquivFin s n tailLabel)))
                    epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume)) := by
      ac_rfl
    _ = (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' n : ℕ, inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              equation579PaperExternalCoverageIntegral
                (n := n) H1 z epsilon (fun w ↦ f₀ w))) := by
      congr 1
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← hsector n]
      ac_rfl
    _ ≤ (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' n : ℕ, inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              equation580PaperCandidateIntegral
                (n := n) H1 z epsilon (fun w ↦ f₀ w))) := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro n
      apply mul_le_mul_right
      apply mul_le_mul_right
      exact (equation579PaperExternalCoverageIntegral_le
        hd H1 z hepsilon (fun w ↦ f₀ w)).trans
          (equation579PaperExternalCandidateIntegral_le
            H1 z epsilon (fun w ↦ f₀ w))

end

end Boltzmann.Estimates
