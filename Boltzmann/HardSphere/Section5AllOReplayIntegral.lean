module

public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Original mixed regular integrals on the actual all-O replay support

The genuine all-O deletion determines a selected C replay, pulled back to
all original physical particles. Its support below requires the ORIGINAL
mixed associated reduction, retaining every original C/O atom time and label.
The proved physical-initial support equivalence identifies the original
regular joint pushforward with ordinary initial volume on this own support.

The literal full regular input is the existing equation-(7.8) Q: its minus
shifts, absolute densities, exact initial-link factor, whole strict time
domain and ORIGINAL epsilon prefactor remain unchanged. The forward bottom
clock of the inverse normalized initial chart remains inside the weight.
No C-only hypothesis or input support equality is assumed. A genuine all-O
deletion is supplied; its existence for full sources is a separate proved
combinatorial result. These are regular-measure identities, not unrestricted
Delta, fixed-end integration, finiteness or all of Proposition 3.25.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The actual time-restricted joint measure maps to ordinary physical
initial volume restricted to the selected replay's OWN labeled reduction
event. The event is proved to agree almost everywhere with actual reduction
existence; no support equality is supplied as an input. -/
theorem section5AllORegularJointMeasure_map_initial_eq_replaySupport
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes source.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain source.layers tau)
    (schedule : source.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet)).map
          (fun state => definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            deletion.source_wellFormed.lineEndWellFormed labels d
            ((definition73BottomClockOriginMeasurableEquiv origin).symm
              (definition73BottomEndPhaseRestriction state.1))) =
      (volume : Measure (Configuration d source.incidence.lineCount)).restrict
        {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧
            reduction.absoluteClockAtomTimes ∈ timeSet} := by
  dsimp only
  rw [deletion.source_wellFormed.definition73ScheduledRegularJointMeasure_restrict_map_initial_eq_labeledReductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas]
  apply Measure.restrict_congr_set
  filter_upwards [deletion.section5_ae_initial_labeledReduction_iff_allOReplay
    hd hlowest labels presentations tau hepsilon schedule] with initial agrees
  exact propext (agrees timeSet)

/-- Every measurable nonnegative initial weight has the actual joint
integral over the selected replay's own reduction support. Ordinary volume,
the complete time event and the existing inverse-clock input are retained;
infinite values are allowed. -/
theorem section5AllORegularJointMeasure_initialWeight_replaySupport
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes source.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain source.layers tau)
    (schedule : source.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (weight : Configuration d source.incidence.lineCount → ℝ≥0∞)
    (hweight : Measurable weight) :
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∫⁻ state in Prod.snd ⁻¹' timeSet,
        weight (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.source_wellFormed.lineEndWellFormed labels d
          ((definition73BottomClockOriginMeasurableEquiv origin).symm
            (definition73BottomEndPhaseRestriction state.1)))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet},
        weight initial ∂(volume : Measure (Configuration d source.incidence.lineCount)) := by
  dsimp only
  rw [deletion.source_wellFormed.setLIntegral_definition73ScheduledRegularJointMeasure_initialWeight_labeledReductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas weight hweight]
  have event : definition73PhysicalLabeledReductionTimeSet
      (d := d) source epsilon tau labels timeSet =ᵐ[volume]
        {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet} := by
    filter_upwards [deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd hlowest labels presentations tau hepsilon schedule] with initial agrees
    exact propext (agrees timeSet)
  rw [Measure.restrict_congr_set event]

/-- Every measurable original bottom weight transfers to the selected
replay's own physical support. The weight is evaluated at the exact forward
clock of the inverse normalized initial chart, without changing its sign. -/
theorem section5AllO_bottomWeight_reductionExistence_eq_replaySupport
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes source.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain source.layers tau)
    (schedule : source.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (weight : Definition73BottomEndPhaseConfiguration d source.incidence → ℝ≥0∞)
    (hweight : Measurable weight) :
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∫⁻ bottom in definition73AssociatedReductionTimeBottomSet source epsilon tau timeSet,
        weight bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)) =
      ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet},
        weight (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            deletion.source_wellFormed.lineEndWellFormed labels d).symm initial))
        ∂(volume : Measure (Configuration d source.incidence.lineCount)) := by
  let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    deletion.source_wellFormed.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := source.incidence) origin
  have physical := deletion.section5AllORegularJointMeasure_initialWeight_replaySupport
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas
    (fun initial => weight (clock (chart.symm initial)))
    (hweight.comp (clock.measurable.comp chart.symm.measurable))
  dsimp only [chart, clock, origin] at physical
  simp only [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply] at physical
  rw [deletion.source_wellFormed.setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight_reductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas weight hweight]
    at physical
  exact physical

/-- The existing literal full regular associated input has the original
epsilon prefactor and original bottom weight on the actual selected replay
support. All original atom times remain in the whole strict real domain. -/
theorem section5AllOFullRegularAssociatedLIntegral_literalEquation78_replaySupport
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hfull : source.IsFull) (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon) :
    let origin : ℝ := ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    schedule.definition73FullRegularAssociatedLIntegral hfull deletion.source_wellFormed.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull hlowest
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
        ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction source epsilon
              (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
            reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
              definition73RealAssociatedTimeDomain source.layers tau},
          ENNReal.ofReal (definition73LiteralEquation78BottomWeight hlowest labels tau fA
            initialLinks (definition73BottomClockOriginMeasurableEquiv origin
              ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
                deletion.source_wellFormed.lineEndWellFormed labels d).symm initial)))
          ∂(volume : Measure (Configuration d source.incidence.lineCount)) := by
  dsimp only
  have bottomVolume :
      (letI : Fintype source.incidence.BottomEnd := Fintype.ofFinite source.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)) := by
    have same : Fintype.ofFinite source.incidence.BottomEnd =
        Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype source.incidence.BottomEnd =>
      (show Measure (Definition73BottomEndPhaseConfiguration d source.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d source.incidence)
        (@MeasureSpace.pi source.incidence.BottomEnd enumeration (fun _ => PhasePoint d)
          (fun _ => inferInstance)))) same
  have literal := schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
    hfull hlowest labels tau fA initialLinks presentations
  rw [bottomVolume] at literal
  rw [literal]
  congr 1
  have events := deletion.source_wellFormed.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon
    (definition73RealAssociatedTimeDomain source.layers tau) (fun _ member => member) schedule
  rw [← Measure.restrict_congr_set events]
  exact deletion.section5AllO_bottomWeight_reductionExistence_eq_replaySupport
    hd hlowest labels presentations tau hepsilon
    (definition73RealAssociatedTimeDomain source.layers tau) (fun _ member => member) schedule
    (measurableSet_definition73RealAssociatedTimeDomain source.layers tau)
    (fun bottom => ENNReal.ofReal
      (definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks bottom))
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks))

end

end Boltzmann.Molecule.AllODeletion
