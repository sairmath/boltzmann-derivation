module

public import Boltzmann.Estimates.Proposition518Equation579FixedNRealCoefficient

/-!
# Ambient measurability of the fixed-`n` equation-(5.79) coefficient

## Paper source

On printed page 34, equation (3.16) fixes the zero-time approximate density by
`fᴬ(0) = f₀`.  On printed page 55, equations (5.74)--(5.79) expand the initial
density in the particle number `n`; equation (5.79) contains the retained-tail
coverage integral and its common fixed-`n` coefficient.  This module proves
measurability in the full ambient retained configuration first for that native
`ENNReal` tail integral, then for the transported real coefficient, and finally
for its pointwise particle-number `tsum`.

## Scope

The tail variables retain their paper labels and are transported to the
implementation carrier only through `equation580TailLabelEquivFin`.  The label
sets `H` and `H1` remain independent, the ambient configuration `z` is not
restricted to either set, and the same `parameters.epsilon` is used throughout.

These results assert only full-`z` measurability.  They do not prove ambient
integrability, dominated convergence, or an interchange of the particle-number
sum with an ambient integral.  They do not specialize to `H0`, factor through a
restricted configuration, construct a forest or cumulant expansion, or prove
Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private noncomputable instance configuration_volume_sigmaFinite
    {d n : ℕ} :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

private theorem measurable_restrictPaperConfiguration
    {d s : ℕ} (H : PaperLabelSubset s) :
    Measurable (restrictPaperConfiguration (d := d) H) := by
  unfold restrictPaperConfiguration
  exact measurable_pi_lambda _ fun label ↦
    measurable_pi_apply
      (⟨label.1, (Finset.mem_powerset.mp H.2) label.2⟩ :
        PaperParticleLabel s)

private theorem measurable_position_restrictPaperConfiguration
    {d s : ℕ} (H : PaperLabelSubset s)
    (label : {label : ℕ // label ∈ H.1}) :
    Measurable (fun z : PaperConfiguration d s ↦
      Boltzmann.position (restrictPaperConfiguration H z label)) := by
  unfold Boltzmann.position
  exact measurable_fst.comp
    ((measurable_pi_apply label).comp
      (measurable_restrictPaperConfiguration H))

private theorem measurable_retainedTailCoverageIndicator_joint
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (epsilon : ℝ) :
    Measurable (fun retainedTail :
        (P → Boltzmann.Position d) × (Q → Boltzmann.Position d) ↦
      retainedTailCoverageIndicator retainedTail.1 retainedTail.2 epsilon) := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.measurable_prod
  intro p _
  apply Measurable.ite
  · change MeasurableSet {retainedTail :
        (P → Boltzmann.Position d) × (Q → Boltzmann.Position d) |
      ∃ q, dist (retainedTail.1 p) (retainedTail.2 q) ≤ epsilon}
    measurability
  · exact measurable_const
  · exact measurable_const

private theorem measurable_retainedPairwiseNonoverlapIndicator
    {d : ℕ} {P : Type*} [Fintype P] (epsilon : ℝ) :
    Measurable (fun retained : P → Boltzmann.Position d ↦
      retainedPairwiseNonoverlapIndicator retained epsilon) := by
  classical
  unfold retainedPairwiseNonoverlapIndicator
  apply Measurable.ite
  · change MeasurableSet {retained : P → Boltzmann.Position d |
      ∀ p q, p ≠ q → epsilon ≤ dist (retained p) (retained q)}
    measurability
  · exact measurable_const
  · exact measurable_const

private theorem
    measurable_equation579PaperRetainedComplementNonoverlapIndicator
    {d s : ℕ} (H1 : PaperLabelSubset s) (epsilon : ℝ) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579PaperRetainedComplementNonoverlapIndicator H1 z epsilon) := by
  classical
  unfold equation579PaperRetainedComplementNonoverlapIndicator
  apply Measurable.ite
  · change MeasurableSet {z : PaperConfiguration d s |
      ∀ (p : Equation580RetainedLabel H1)
        (q : PaperComplementLabel s H1.1),
        epsilon ≤ dist
          (Boltzmann.position (restrictPaperConfiguration H1 z p))
          (Boltzmann.position (z ⟨q.1, q.2.1⟩))}
    rw [show {z : PaperConfiguration d s |
        ∀ (p : Equation580RetainedLabel H1)
          (q : PaperComplementLabel s H1.1),
          epsilon ≤ dist
            (Boltzmann.position (restrictPaperConfiguration H1 z p))
            (Boltzmann.position (z ⟨q.1, q.2.1⟩))} =
      ⋂ p : Equation580RetainedLabel H1,
        ⋂ q : PaperComplementLabel s H1.1,
          {z : PaperConfiguration d s |
            epsilon ≤ dist
              (Boltzmann.position (restrictPaperConfiguration H1 z p))
              (Boltzmann.position (z ⟨q.1, q.2.1⟩))} by
          ext z
          simp]
    apply MeasurableSet.iInter
    intro p
    apply MeasurableSet.iInter
    intro q
    apply measurableSet_le measurable_const
    exact (measurable_position_restrictPaperConfiguration H1 p).dist
      (by
        unfold Boltzmann.position
        exact measurable_fst.comp
          (measurable_pi_apply
            (⟨q.1, q.2.1⟩ : PaperParticleLabel s)))
  · exact measurable_const
  · exact measurable_const

private theorem measurable_equation579PaperExternalIndicator
    {d s : ℕ} (H1 : PaperLabelSubset s) (epsilon : ℝ) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579PaperExternalIndicator H1 z epsilon) := by
  unfold equation579PaperExternalIndicator
  exact (measurable_retainedPairwiseNonoverlapIndicator
      (d := d) (P := Equation580RetainedLabel H1) epsilon).comp (by
        apply measurable_pi_lambda
        intro p
        exact measurable_position_restrictPaperConfiguration H1 p) |>.mul
    (measurable_equation579PaperRetainedComplementNonoverlapIndicator
      (d := d) H1 epsilon)

private theorem measurable_equation579FixedNTailCoverageIntegrand_joint
    {d s n : ℕ} (H1 : PaperLabelSubset s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun zz :
        PaperConfiguration d s × Boltzmann.Configuration d n ↦
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 zz.1 retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zz.2 (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zz.2) := by
  have hcoverage :=
    measurable_retainedTailCoverageIndicator_joint
      (d := d) (P := Equation580RetainedLabel H1)
      (Q := Equation580TailLabel s n) epsilon
  have hpositions : Measurable (fun zz :
      PaperConfiguration d s × Boltzmann.Configuration d n ↦
      ((fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 zz.1 retainedLabel)),
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zz.2 (equation580TailLabelEquivFin s n tailLabel))))) := by
    apply Measurable.prodMk
    · apply measurable_pi_lambda
      intro p
      exact (measurable_position_restrictPaperConfiguration H1 p).comp
        measurable_fst
    · apply measurable_pi_lambda
      intro q
      unfold Boltzmann.position
      exact measurable_fst.comp
        ((measurable_pi_apply (equation580TailLabelEquivFin s n q)).comp
          measurable_snd)
  exact (hcoverage.comp hpositions).mul
    ((measurable_productDensity f0.measurable_toFun).comp measurable_snd)

/-- The exact native fixed-`n` tail coverage integral is measurable in the
full retained ambient configuration. -/
theorem measurable_equation579FixedNTailCoverageIntegral
    {d s n : ℕ} (H1 : PaperLabelSubset s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579FixedNTailCoverageIntegral (n := n) H1 z epsilon f0) := by
  unfold equation579FixedNTailCoverageIntegral
  exact (measurable_equation579FixedNTailCoverageIntegrand_joint
    H1 epsilon f0).lintegral_prod_right

private theorem measurable_initialDensityTensor
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal) := by
  classical
  apply Finset.measurable_prod
  intro label _
  exact (data.initialOneParticleDensity.measurable_toFun.comp
    ((measurable_pi_apply label).comp
      (measurable_restrictPaperConfiguration H))).ennreal_toReal

/-- Equation (3.16) transports measurability to the fixed-`n` real
equation-(5.79) coefficient on the full ambient configuration. -/
theorem measurable_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (n : ℕ) (H1 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      equation579FixedNRealCoefficient data H n H1 z) := by
  have heq : (fun z : PaperConfiguration d s ↦
      equation579FixedNRealCoefficient data H n H1 z) =
      fun z ↦
        (∏ label : {label : ℕ // label ∈ H.1},
            (data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)).toReal) *
          equation579FixedNRealGrandCanonicalWeight
            d parameters.epsilon data.initialOneParticleDensity n *
          (equation579PaperExternalIndicator
            H1 z parameters.epsilon).toReal *
          (equation579FixedNTailCoverageIntegral
            (n := n) H1 z parameters.epsilon
              data.initialOneParticleDensity).toReal := by
    funext z
    unfold equation579FixedNRealCoefficient
    congr 4
    funext label
    exact (initialOneParticleDensity_toReal_eq_fA_zero
      h316 (restrictPaperConfiguration H z label)).symm
  rw [heq]
  exact (((measurable_initialDensityTensor data H).mul
      measurable_const).mul
    (measurable_equation579PaperExternalIndicator
      (d := d) H1 parameters.epsilon).ennreal_toReal).mul
    (measurable_equation579FixedNTailCoverageIntegral
      (d := d) (n := n) H1 parameters.epsilon
        data.initialOneParticleDensity).ennreal_toReal

/-- The pointwise particle-number `tsum` of the fixed-`n` real coefficients is
measurable.  This does not interchange the sum with an ambient integral. -/
theorem measurable_tsum_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) := by
  exact Measurable.tsum fun n ↦
    measurable_equation579FixedNRealCoefficient h316 H n H1

#print axioms measurable_equation579FixedNTailCoverageIntegral
#print axioms measurable_equation579FixedNRealCoefficient
#print axioms measurable_tsum_equation579FixedNRealCoefficient

end

end Boltzmann.Estimates
