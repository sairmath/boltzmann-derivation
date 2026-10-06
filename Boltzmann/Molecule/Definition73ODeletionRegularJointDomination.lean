module

public import Boltzmann.Molecule.Definition73ODeletionTimeDomain
public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Boltzmann.Molecule.ODeletionAutomaticNormalization

/-!
# Actual regular joint-measure domination under one O-deletion

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67; Definitions 8.1 and 8.10 and Proposition 8.13,
printed pages 67--72. Complete relevant cutting context: pages 67--73.

The actual certified bottom-end bijection preserves ordinary product phase
volume, including empty ends. On every actual regular state the genuine
state transport commutes with that bottom chart. Each original raw fiber
is either zero or the Dirac measure at its complete regular extension.
In the latter case, actual phase descent and retained-contact regularity
construct the target Dirac extension. Thus the pushforward fiber, and
then the actual all-bottom joint measure, is below the target measure.

The whole strict layer/parent-time domain is preserved by actual retained
clocks. No target regularity, target order, mass bound or integral comparison
is postulated. The finite-volume enumeration bridge is explicit and does
not replace the original volume. Every real epsilon, every dimension and
all retained real clocks are allowed. No fullness is used for measure
domination; only the literal full-source epsilon-exponent theorem uses it,
and target fullness is derived by the actual deletion.

These are regular-only measures integrating ALL bottoms, not arbitrary
fixed-end disintegrations or the unrestricted printed Delta operator.
Full Proposition 8.13, physical-indicator identification and prescribed
history correspondence are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

attribute [local instance] Fintype.ofFinite

/-- The actual deletion's bottom-end bijection, acting on literal phase tuples. -/
def definition73BottomPhaseMeasurableEquiv (deletion : ODeletion source target) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d source.incidence ≃ᵐ
      Definition73BottomEndPhaseConfiguration d target.incidence :=
  MeasurableEquiv.piCongrLeft (fun _ : target.incidence.BottomEnd =>
    Boltzmann.PhasePoint d) deletion.bottomEndEquiv

/-- No scalar factor accompanies the actual bottom-phase reindexing. -/
theorem measurePreserving_definition73BottomPhaseMeasurableEquiv
    (deletion : ODeletion source target) (d : ℕ) :
    MeasurePreserving (deletion.definition73BottomPhaseMeasurableEquiv d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d) deletion.bottomEndEquiv

/-- The actual state transport is measurable, including its retained real clocks. -/
theorem measurable_definition73RealAssociatedStateTransport
    (deletion : ODeletion source target) (d : ℕ) :
    Measurable (deletion.definition73RealAssociatedStateTransport (d := d)) := by
  apply Measurable.prodMk
  · exact (deletion.measurable_upperRepresentativePhaseTransport d).comp measurable_fst
  · exact measurable_pi_lambda _ (fun atom =>
      (measurable_pi_apply (deletion.atomEquiv.symm atom).1).comp measurable_snd)

/-- The bottom reader commutes with the literal state deletion on actual regular states. -/
theorem definition73BottomPhaseRestriction_stateTransport_of_regular
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    definition73BottomEndPhaseRestriction
        (deletion.definition73RealAssociatedStateTransport state).1 =
      deletion.definition73BottomPhaseMeasurableEquiv d
        (definition73BottomEndPhaseRestriction state.1) := by
  funext edge
  obtain ⟨original, rfl⟩ := deletion.bottomEndEquiv.surjective edge
  change deletion.upperRepresentativePhaseTransport state.1
      (deletion.bottomEndEquiv original).1 = _
  rw [deletion.upperRepresentativePhaseTransport_bottomEndEquiv_of_regular
    presentations epsilon state hregular original]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    deletion.bottomEndEquiv (definition73BottomEndPhaseRestriction state.1) original).symm

/-- Deleting an O-atom pushes each actual regular raw boundary fiber below
the target fiber. Both the target contact equations and its bottom data are derived. -/
theorem definition73RawBottomBoundaryKernel_map_stateTransport_le
    (deletion : ODeletion source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    (sourceSchedule.definition73RawBottomBoundaryKernel sourcePresentations epsilon bottom).map
        deletion.definition73RealAssociatedStateTransport ≤
      targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom) := by
  by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d source.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := hexists
    have targetBottom := deletion.definition73BottomPhaseRestriction_stateTransport_of_regular
      sourcePresentations epsilon state hregular
    rw [hbottom] at targetBottom
    have targetRegular := deletion.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
      sourcePresentations targetPresentations epsilon state hregular
    rw [sourceSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon bottom
      state hbottom hregular,
      targetSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon _
        (deletion.definition73RealAssociatedStateTransport state) targetBottom targetRegular,
      Measure.map_dirac' (deletion.measurable_definition73RealAssociatedStateTransport d)]
  · rw [sourceSchedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon bottom hexists,
      Measure.map_zero]
    exact bot_le

/-- Ordinary bottom volume and the actual zero/Dirac fibers give the joint
measure domination, without assuming the desired integral comparison. -/
theorem definition73ScheduledRegularJointMeasure_map_stateTransport_le
    (deletion : ODeletion source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).map deletion.definition73RealAssociatedStateTransport ≤
      targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  apply Measure.le_iff.mpr
  intro states hstates
  have htransport := deletion.measurable_definition73RealAssociatedStateTransport d
  rw [Measure.map_apply htransport hstates,
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply (htransport hstates) (Kernel.aemeasurable _),
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure,
    Measure.bind_apply hstates (Kernel.aemeasurable _)]
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  calc
    _ ≤ ∫⁻ bottom, targetSchedule.definition73RawBottomBoundaryKernel
        targetPresentations epsilon (deletion.definition73BottomPhaseMeasurableEquiv d bottom)
        states ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)) := by
      apply lintegral_mono
      intro bottom
      have bound := Measure.le_iff.mp
        (deletion.definition73RawBottomBoundaryKernel_map_stateTransport_le
          sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon bottom)
        states hstates
      rwa [Measure.map_apply htransport hstates] at bound
    _ = _ := (deletion.measurePreserving_definition73BottomPhaseMeasurableEquiv d).lintegral_comp
      (Kernel.measurable_coe _ hstates)

/-- The same actual domination retains the whole strict source and target
time domains. No clock ordering or membership is assumed on the target. -/
theorem definition73ScheduledRegularJointMeasure_restrict_domain_map_stateTransport_le
    (deletion : ODeletion source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).restrict
      {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        deletion.definition73RealAssociatedStateTransport ≤
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have htransport := deletion.measurable_definition73RealAssociatedStateTransport d
  have targetMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have inclusion :
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} ⊆
      deletion.definition73RealAssociatedStateTransport ⁻¹'
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    intro state hstate
    exact deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain tau state.2 hstate
  have first := Measure.map_mono (Measure.restrict_mono_set
    (sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) inclusion)
    htransport
  rw [← Measure.restrict_map htransport targetMeasurable] at first
  exact first.trans (Measure.restrict_mono_measure
    (deletion.definition73ScheduledRegularJointMeasure_map_stateTransport_le
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon) _)

/-- The literal integer epsilon exponent is unchanged for full source data;
target fullness is proved by the actual deletion, not supplied separately. -/
theorem definition73AssociatedEpsilonExponent_eq_of_full
    (deletion : ODeletion source target) (d : ℕ) (hfull : source.IsFull) :
    definition73AssociatedEpsilonExponent d source.incidence =
      definition73AssociatedEpsilonExponent d target.incidence := by
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d source
      deletion.sourceWellFormed hfull,
    definition73AssociatedEpsilonExponent_eq_particleLines_of_full d target
      deletion.targetWellFormed (deletion.target_isFull hfull)]
  have counts := deletion.lineCount_eq
  simpa only [RawIncidence.particleLineNumber, RawIncidence.lineFinset,
    Finset.card_univ, Identity.card] using congrArg
      (fun n : ℕ => -((d - 1 : ℕ) : ℤ) * (n : ℤ)) counts

end

end Boltzmann.Molecule.ODeletion
