module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoefficient

/-!
# Local canonical-`H0` coverage to the equation-(5.80) candidate

## Source map and extension bridge

Equation (5.79) on printed page 55 contains the retained-pairwise,
retained-to-complement, and retained-to-tail coverage factors.  The existing
canonical-`H0` coefficient keeps the pairwise factor and only the cross factor
from `H1` to `H0 \ H1`, on a local `H0` configuration.  Equation (5.80), on
the same page, bounds the retained-to-tail coverage product by its finite
subset candidate on the literal full paper carrier.

This module supplies the missing representation bridge.  It extends a local
`H0` configuration explicitly by zero outside `H0` and proves that restriction
to every later `H1 subset H0` recovers the original local phase coordinates.
The candidate depends on those retained coordinates and the independent tail
configuration, so the arbitrary complement values are not used.

The local zero-one external indicator (pairwise times cross) is bounded
directly by the retained-pairwise indicator.  The exact pointwise
equation-(5.80) theorem then replaces the
retained-to-tail coverage factor by the candidate, after which the remaining
pairwise zero-one factor is dropped.  This sectorwise inequality passes
through the unchanged partition normalization, inverse factorials, activity
powers, tail nonoverlap domains, and infinite particle-number sum.

## Nonclaims

The explicit extension is a Lean representation device, not a paper
far-particle construction.  This module does not compare the local restricted
series with the smaller ambient external series or reverse the known ambient
inequality.  It does not restore the outside-`H0` far factor, prove an
equation-(5.81) estimate, choose an epsilon threshold, derive a spatial-density
bound, construct a molecule family or forest, prove full signed (5.79), prove
complete (5.82), establish a cumulant representation or Proposition 5.18,
supply the missing `B0` estimate, prove the zero-time bound, or prove Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Extend a local `H0` configuration by zero on the complement.  Candidate
terms below use only the coordinates in a later `H1 subset H0`. -/
noncomputable def equation579H0PaperConfigurationExtension
    {d s : ℕ} (H0 : PaperLabelSubset s)
    (zH0 : LabelConfiguration d H0.1) : PaperConfiguration d s :=
  fun label ↦ if hlabel : label.1 ∈ H0.1 then
    zH0 ⟨label.1, hlabel⟩ else 0

/-- Restricting the explicit extension to `H1 subset H0` recovers exactly the
corresponding local phase coordinate. -/
@[simp] theorem restrictPaperConfiguration_H1_equation579H0PaperConfigurationExtension
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (label : Equation580RetainedLabel H1) :
    restrictPaperConfiguration H1
        (equation579H0PaperConfigurationExtension H0 zH0) label =
      zH0 ⟨label.1, hH1 label.2⟩ := by
  simp [restrictPaperConfiguration, equation579H0PaperConfigurationExtension,
    hH1 label.2]

private theorem retainedPairwiseNonoverlapIndicator_le_one_for_H0_bridge
    {d : ℕ} {P : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d) (epsilon : ℝ) :
    retainedPairwiseNonoverlapIndicator retained epsilon ≤ 1 := by
  classical
  unfold retainedPairwiseNonoverlapIndicator
  split_ifs <;> simp

private theorem equation579H0RestrictedExternalIndicator_le_pairwise_for_bridge
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (epsilon : ℝ) :
    equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon ≤
      retainedPairwiseNonoverlapIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon := by
  classical
  unfold equation579H0RestrictedExternalIndicator
  split_ifs <;> simp

private theorem equation579H0RestrictedExternalIndicator_le_one_for_bridge
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (epsilon : ℝ) :
    equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon ≤ 1 :=
  (equation579H0RestrictedExternalIndicator_le_pairwise_for_bridge
    H0 H1 hH1 zH0 epsilon).trans
      (retainedPairwiseNonoverlapIndicator_le_one_for_H0_bridge
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon)

private noncomputable def equation579H0RestrictedCoverageIntegralForBridge
    {d s n : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (epsilon : ℝ) (f0 : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n in
      Boltzmann.nonoverlapSet d n epsilon,
    equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon *
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity f0 zTail ∂volume

private theorem equation579H0RestrictedCoverageIntegralForBridge_le_candidate
    {d s n : ℕ} (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : Boltzmann.PhasePoint d → ℝ≥0∞) :
    equation579H0RestrictedCoverageIntegralForBridge
        (n := n) H0 H1 hH1 zH0 epsilon f0 ≤
      equation580PaperCandidateIntegral (n := n) H1
        (equation579H0PaperConfigurationExtension H0 zH0) epsilon f0 := by
  unfold equation579H0RestrictedCoverageIntegralForBridge
    equation580PaperCandidateIntegral
  apply lintegral_mono
  intro zTail
  suffices hpoint :
      equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon *
          retainedTailCoverageIndicator
            (fun retainedLabel : Equation580RetainedLabel H1 ↦
              Boltzmann.position
                (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
            (fun tailLabel : Equation580TailLabel s n ↦
              Boltzmann.position
                (zTail (equation580TailLabelEquivFin s n tailLabel)))
            epsilon ≤
        equation580PaperCandidateSubsetSum H1
          (equation579H0PaperConfigurationExtension H0 zH0) zTail epsilon by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_right hpoint (productDensity f0 zTail)
  calc
    equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon *
        retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon ≤
      retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon *
        retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon :=
      mul_le_mul_left
        (equation579H0RestrictedExternalIndicator_le_pairwise_for_bridge
          H0 H1 hH1 zH0 epsilon) _
    _ ≤ retainedPairwiseNonoverlapIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon *
        equation580PaperCandidateSubsetSum H1
          (equation579H0PaperConfigurationExtension H0 zH0) zTail epsilon := by
      have hretained :
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1
                (equation579H0PaperConfigurationExtension H0 zH0)
                  retainedLabel)) =
            fun retainedLabel : Equation580RetainedLabel H1 ↦
              Boltzmann.position
                (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩) := by
        funext retainedLabel
        rw [restrictPaperConfiguration_H1_equation579H0PaperConfigurationExtension
          H0 H1 hH1]
      have hcandidate :=
        equation580PaperCandidateSubsetSum_pointwise_of_external_nonoverlap
          hd H1 (equation579H0PaperConfigurationExtension H0 zH0) zTail
            hepsilon
      rw [hretained] at hcandidate
      exact hcandidate
    _ ≤ 1 * equation580PaperCandidateSubsetSum H1
          (equation579H0PaperConfigurationExtension H0 zH0) zTail epsilon :=
      mul_le_mul_left
        (retainedPairwiseNonoverlapIndicator_le_one_for_H0_bridge
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon) _
    _ = equation580PaperCandidateSubsetSum H1
          (equation579H0PaperConfigurationExtension H0 zH0) zTail epsilon :=
      one_mul _

/-- The local native `H0`-restricted coverage series is bounded by the
integrated equation-(5.80) candidate at the explicit full extension. -/
theorem
    grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_equation580PaperCandidateSeries
    {d s : ℕ} (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) :
    grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
        H0 H1 hH1 zH0 epsilon f0 ≤
      (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        (∑' n : ℕ, inverseFactorial n *
          (boltzmannGradActivity d epsilon ^ n *
            equation580PaperCandidateIntegral (n := n) H1
              (equation579H0PaperConfigurationExtension H0 zH0) epsilon
                (fun w ↦ f0 w))) := by
  have hexternal :
      equation579H0RestrictedExternalIndicator
          H0 H1 hH1 zH0 epsilon ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (equation579H0RestrictedExternalIndicator_le_one_for_bridge
        H0 H1 hH1 zH0 epsilon)
  have hsector : ∀ n : ℕ,
      equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon *
          (∫⁻ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            retainedTailCoverageIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
              (fun tailLabel : Equation580TailLabel s n ↦
                Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
              epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume) =
        equation579H0RestrictedCoverageIntegralForBridge
          (n := n) H0 H1 hH1 zH0 epsilon (fun w ↦ f0 w) := by
    intro n
    unfold equation579H0RestrictedCoverageIntegralForBridge
    rw [← lintegral_const_mul'
      (equation579H0RestrictedExternalIndicator
        H0 H1 hH1 zH0 epsilon) _ hexternal]
    apply lintegral_congr
    intro zTail
    rw [mul_assoc]
  unfold grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
  calc
    equation579H0RestrictedExternalIndicator H0 H1 hH1 zH0 epsilon *
          ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d epsilon ^ n *
                ∫⁻ zTail : Boltzmann.Configuration d n in
                    Boltzmann.nonoverlapSet d n epsilon,
                  retainedTailCoverageIndicator
                    (fun retainedLabel : Equation580RetainedLabel H1 ↦
                      Boltzmann.position
                        (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
                    (fun tailLabel : Equation580TailLabel s n ↦
                      Boltzmann.position
                        (zTail
                          (equation580TailLabelEquivFin s n tailLabel)))
                    epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume)) =
        (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          (equation579H0RestrictedExternalIndicator
              H0 H1 hH1 zH0 epsilon *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d epsilon ^ n *
                ∫⁻ zTail : Boltzmann.Configuration d n in
                    Boltzmann.nonoverlapSet d n epsilon,
                  retainedTailCoverageIndicator
                    (fun retainedLabel : Equation580RetainedLabel H1 ↦
                      Boltzmann.position
                        (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
                    (fun tailLabel : Equation580TailLabel s n ↦
                      Boltzmann.position
                        (zTail
                          (equation580TailLabelEquivFin s n tailLabel)))
                    epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume)) := by
      ac_rfl
    _ = (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          (∑' n : ℕ, inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              equation579H0RestrictedCoverageIntegralForBridge
                (n := n) H0 H1 hH1 zH0 epsilon (fun w ↦ f0 w))) := by
      congr 1
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← hsector n]
      ac_rfl
    _ ≤ (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          (∑' n : ℕ, inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              equation580PaperCandidateIntegral (n := n) H1
                (equation579H0PaperConfigurationExtension H0 zH0) epsilon
                  (fun w ↦ f0 w))) := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro n
      apply mul_le_mul_right
      apply mul_le_mul_right
      exact equation579H0RestrictedCoverageIntegralForBridge_le_candidate
        hd H0 H1 hH1 zH0 hepsilon (fun w ↦ f0 w)

end

end Boltzmann.Estimates
