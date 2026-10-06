module

public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Actual O-deletion comparison on the original full-real regular carrier

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.5)--(7.8),
Proposition 7.5 and Proposition 8.13, printed pages 64--67 and 72;
the complete cutting context on pages 67--73 is retained.

The actual one-step state deletion is conjugated by the proved full-real
associated coordinate charts. Its pushforward regular measure is below
the target regular measure, unwindowed and with each side's entire strict
time domain. The original integer epsilon exponent and hence the literal
epsilon factor are equal, not bounded with an additional epsilon loss.
Target fullness follows from the source's fullness.

For a measurable target observable pulled back through that actual map,
the nonnegative lower associated functional decreases, allowing infinite
values and every real epsilon. Target L1 gives signed source L1 without
assuming it separately. For a target-AE nonnegative integrable real
observable and positive epsilon, the corresponding real functional also
decreases. The real integral is not silently used on divergent data.

The observable correspondence is explicit. No arbitrary source observable
depending on the deleted clock is asserted to descend. These are the
existing regular-only measures on original full-real coordinates, not the
unrestricted Delta, arbitrary fixed-end operators or full Proposition 8.13.
No physical acceptance or grazing/endpoint theorem is added as a conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual all-edge O-deletion, expressed in the original full real
associated coordinates on both sides. No deleted time is clamped or replaced. -/
def definition73FullRealAssociatedStateTransport
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (input : Definition73RealAssociatedVariables d source.incidence) :
    Definition73RealAssociatedVariables d target.incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm
    (deletion.definition73RealAssociatedStateTransport
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input))

/-- Both genuine coordinate charts and the actual deletion are measurable. -/
theorem measurable_definition73FullRealAssociatedStateTransport
    (deletion : ODeletion source target) (hfull : source.IsFull) (d : ℕ) :
    Measurable (deletion.definition73FullRealAssociatedStateTransport (d := d) hfull) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm.measurable.comp
    ((deletion.measurable_definition73RealAssociatedStateTransport d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)

/-- The constructed original-carrier regular measure decreases under the
actual O-deletion. Target fullness and both measure/chart bridges are proved. -/
theorem definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) hfull
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon).map
        (deletion.definition73FullRealAssociatedStateTransport hfull) ≤
    targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
      deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon := by
  have bound := deletion.definition73ScheduledRegularJointMeasure_map_stateTransport_le
    (d := d) sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon,
    ← targetSchedule.definition73FullRegularAssociatedMeasure_map_allEdge
      (deletion.target_isFull hfull) deletion.targetWellFormed.linePathWellFormed
      targetPresentations epsilon] at bound
  have mapped := Measure.map_mono bound
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm.measurable
  rw [MeasurableEquiv.map_symm_map] at mapped
  rw [Measure.map_map (deletion.measurable_definition73RealAssociatedStateTransport d)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable,
    Measure.map_map
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (deletion.target_isFull hfull)).symm.measurable
      ((deletion.measurable_definition73RealAssociatedStateTransport d).comp
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)] at mapped
  exact mapped

/-- The entire strict layer/parent-time domain is preserved in the
original full real coordinates, and so is the restricted measure bound. -/
theorem definition73FullRegularAssociatedMeasure_restrict_domain_map_stateTransport_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        (deletion.definition73FullRealAssociatedStateTransport hfull) ≤
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have htransport := deletion.measurable_definition73FullRealAssociatedStateTransport hfull d
  have targetMeasurable : MeasurableSet
      {input : Definition73RealAssociatedVariables d target.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have inclusion :
      {input : Definition73RealAssociatedVariables d source.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} ⊆
      deletion.definition73FullRealAssociatedStateTransport hfull ⁻¹'
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    intro input hinput
    exact deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain tau input.2 hinput
  have first := Measure.map_mono (Measure.restrict_mono_set
    (sourceSchedule.definition73FullRegularAssociatedMeasure hfull
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon) inclusion) htransport
  rw [← Measure.restrict_map htransport targetMeasurable] at first
  exact first.trans (Measure.restrict_mono_measure
    (deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le hfull
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon) _)

/-- The original integer epsilon factor is literally unchanged, for every
real diameter, including zero and negative values. -/
theorem definition73AssociatedEpsilonFactor_eq_of_full
    (deletion : ODeletion source target) (d : ℕ) (hfull : source.IsFull) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source.incidence epsilon =
      definition73AssociatedEpsilonFactor d target.incidence epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [deletion.definition73AssociatedEpsilonExponent_eq_of_full d hfull]

/-- Regular-only Proposition 8.13 comparison on the original full-real
carrier for an actual target observable pulled back along deletion. -/
theorem definition73FullRegularAssociatedLIntegral_stateTransport_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {Q : Definition73RealAssociatedVariables d target.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
        (Q ∘ deletion.definition73FullRealAssociatedStateTransport hfull) ≤
      targetSchedule.definition73FullRegularAssociatedLIntegral (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon Q := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [deletion.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon]
  apply mul_le_mul_right
  simp only [Function.comp_apply]
  rw [← lintegral_map hQ
    (deletion.measurable_definition73FullRealAssociatedStateTransport hfull d)]
  exact lintegral_mono'
    (deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le hfull
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon) le_rfl

/-- The literal prefactor comparison also holds with each side's entire
strict domain, not just an unwindowed integral or a substituted total order. -/
theorem definition73FullRegularAssociatedLIntegral_domain_stateTransport_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    {Q : Definition73RealAssociatedVariables d target.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
        ({input | input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}.indicator
          (Q ∘ deletion.definition73FullRealAssociatedStateTransport hfull)) ≤
      targetSchedule.definition73FullRegularAssociatedLIntegral (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon
        ({input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q) := by
  have sourceMeasurable : MeasurableSet
      {input : Definition73RealAssociatedVariables d source.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain source.layers tau).preimage measurable_snd
  have targetMeasurable : MeasurableSet
      {input : Definition73RealAssociatedVariables d target.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [deletion.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon,
    lintegral_indicator sourceMeasurable, lintegral_indicator targetMeasurable]
  apply mul_le_mul_right
  simp only [Function.comp_apply]
  rw [← lintegral_map hQ
    (deletion.measurable_definition73FullRealAssociatedStateTransport hfull d)]
  exact lintegral_mono'
    (deletion.definition73FullRegularAssociatedMeasure_restrict_domain_map_stateTransport_le hfull
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon tau) le_rfl

/-- Target L1 suffices for the actual pulled-back source observable's L1.
This includes signed real observables and does not assume source integrability. -/
theorem integrable_definition73FullRealAssociatedStateTransport
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {Q : Definition73RealAssociatedVariables d target.incidence → ℝ}
    (hQ : Integrable Q
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon)) :
    Integrable (Q ∘ deletion.definition73FullRealAssociatedStateTransport hfull)
      (sourceSchedule.definition73FullRegularAssociatedMeasure hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon) := by
  exact (hQ.mono_measure
    (deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le hfull
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon)).comp_measurable
    (deletion.measurable_definition73FullRealAssociatedStateTransport hfull d)

/-- For a nonnegative integrable target observable and positive source
diameter, the real regular associated functional decreases with no epsilon loss. -/
theorem definition73FullRegularAssociatedIntegral_stateTransport_le
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {Q : Definition73RealAssociatedVariables d target.incidence → ℝ}
    (hQ : Integrable Q
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon))
    (hnonnegative : 0 ≤ᵐ[targetSchedule.definition73FullRegularAssociatedMeasure
      (deletion.target_isFull hfull) deletion.targetWellFormed.linePathWellFormed
      targetPresentations epsilon] Q) :
    sourceSchedule.definition73FullRegularAssociatedIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
        (Q ∘ deletion.definition73FullRealAssociatedStateTransport hfull) ≤
      targetSchedule.definition73FullRegularAssociatedIntegral (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon Q := by
  have bound := deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le (d := d)
    hfull sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  have hsmall := hQ.mono_measure bound
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [deletion.definition73AssociatedEpsilonFactor_eq_of_full d hfull epsilon]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (zpow_pos hepsilon _))
  simp only [Function.comp_apply]
  rw [← integral_map
    (deletion.measurable_definition73FullRealAssociatedStateTransport hfull d).aemeasurable
    hsmall.aestronglyMeasurable]
  exact integral_mono_measure bound hnonnegative hQ

end

end Boltzmann.Molecule.ODeletion
