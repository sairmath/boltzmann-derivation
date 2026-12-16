module

public import Boltzmann.HardSphere.Section5PrescribedReplayRawLIntegral
public import Boltzmann.HardSphere.Section5AlexanderReplayLiteralIntegral

/-!
# Original full-C regular associated integrals on literal replay output fibers

The existing physical reduction-existence event is null measurable. Its
proved AE identification with the selected replay's OWN labeled reduction
support supplies the original support indicator to nonnegative raw transfer.
Thus the already proved physical-initial form of the literal equation-(7.8)
regular integral also has an exact output-fiber form without integrability
or finite-mass assumptions.

The printed minus input and its explicit forward bottom-clock chart are
retained, along with the original epsilon prefactor, full real time domain,
labels and every initial preimage. No geometric Definition-3.17 oracle is
identified, no sign correction is imposed, and no unrestricted Delta or
arbitrary fixed-end Proposition-7.5 identity is asserted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed
open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal ENNReal
noncomputable section

/-- The existing replay's own original labeled reduction event is NULL
measurable, by the already proved physical existence comparison. -/
theorem section5_nullMeasurableSet_alexanderReplayReductionSupport
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (dimension : 2 ≤ d)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (allC : data.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (domain : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (measurable : MeasurableSet timeSet) :
    NullMeasurableSet
      {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
          ((alexanderModifiedDynamicsRegularRealization dimension positive
            (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
        reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
      (volume : Measure (Configuration d data.incidence.lineCount)) := by
  have original := wf.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
    dimension lowest labels presentations tau positive timeSet domain schedule measurable
  apply original.congr
  filter_upwards [wf.section5_ae_initial_labeledReduction_iff_alexanderReplay
    dimension lowest labels presentations tau positive allC schedule] with initial agrees
  exact propext (agrees timeSet)

/-- Keep the ORIGINAL replay reduction-support indicator inside every
literal output fiber. Its nonnegative integral equals the original supported
input integral, allowing null-measurable supports and infinite weights. -/
theorem section5_lintegral_rawFiber_reductionSupport
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (dimension : 2 ≤ d)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (allC : data.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (domain : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (timeMeasurable : MeasurableSet timeSet) (query : ℝ≥0)
    (weight : Configuration d data.incidence.lineCount → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
      (replay.trajectory initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet}
    AEMeasurable (fun output =>
      ∑' initial : {initial // replay.flowMap query initial = output},
        support.indicator weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // replay.flowMap query initial = output},
        support.indicator weight initial.1) = ∫⁻ initial in support, weight initial := by
  dsimp only
  have supportMeasurable := wf.section5_nullMeasurableSet_alexanderReplayReductionSupport
    dimension lowest labels presentations tau positive allC timeSet domain schedule timeMeasurable
  have laws := section5_prescribedReplay_rawFiber_aemeasurable_and_lintegral
    wf dimension positive labels query _ (measurable.indicator₀ supportMeasurable)
  rw [lintegral_indicator₀ supportMeasurable] at laws
  exact laws

/-- The full-C regular associated integral of the LITERAL printed (7.8)
input equals the raw output-fiber integral with its original support and
unchanged epsilon factor. The explicit clock chart remains in the weight. -/
theorem section5FullRegularAssociatedLIntegral_literalEquation78_rawFiber
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (dimension : 2 ≤ d)
    (full : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (allC : data.IsCMolecule) (schedule : data.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
      (replay.trajectory initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain data.layers tau}
    let weight := fun initial => ENNReal.ofReal
      (definition73LiteralEquation78BottomWeight lowest labels tau fA initialLinks
        (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm initial)))
    schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ output, ∑' initial :
          {initial // replay.flowMap (associatedTransportTime data tau.1) initial = output},
            support.indicator weight initial.1 := by
  dsimp only
  rw [wf.section5FullRegularAssociatedLIntegral_literalEquation78_alexanderReplaySupport
    dimension full lowest labels presentations tau positive allC schedule fA initialLinks]
  congr 1
  have weightMeasurable : Measurable (fun initial => ENNReal.ofReal
      (definition73LiteralEquation78BottomWeight lowest labels tau fA initialLinks
        (definition73BottomClockOriginMeasurableEquiv
          (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm initial)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_definition73LiteralEquation78BottomWeight lowest labels tau fA initialLinks).comp
        ((definition73BottomClockOriginMeasurableEquiv _).measurable.comp
          (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm.measurable))
  exact (wf.section5_lintegral_rawFiber_reductionSupport dimension lowest labels presentations
    tau positive allC (definition73RealAssociatedTimeDomain data.layers tau)
    (fun _ member => member) schedule
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
    (associatedTransportTime data tau.1) _ weightMeasurable.aemeasurable).2.symm

end
end Boltzmann.Molecule.MoleculeData.WellFormed
