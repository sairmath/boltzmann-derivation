module

public import Boltzmann.Molecule.Definition73Equation78PlusIntegral
public import Boltzmann.Molecule.Definition73Equation78PlusInitialWeight
public import Boltzmann.HardSphere.Section5ReplayLiteralRawFiberIntegral

/-!
# Approved equation (7.8) plus integrals on the existing replay support

Reuse the original physical support transport and nonnegative raw-fiber law
with the already defined plus-magnitude input. The clock chart is unchanged:
definition73BottomClockOriginMeasurableEquiv origin is freeTransport(-origin).
In particular it is not flipped or applied twice. For a general positive
lowest layer the exact initial-link factor is still evaluated on that chart.
All original factors, labels, time domains, support indicators and raw
preimages remain. The results concern full C molecules and the same regular
associated functional, not an unrestricted Delta or geometric 3.17 identity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed
open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal ENNReal
noncomputable section

/-- The existing approved plus full regular associated input has the original
epsilon prefactor and original bottom weight on the actual selected replay
support. All original atom times remain in the whole strict real domain. -/
theorem section5FullRegularAssociatedLIntegral_equation78Plus_alexanderReplaySupport
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hfull : data.IsFull) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule)
    (schedule : data.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    schedule.definition73FullRegularAssociatedLIntegral hfull hWF.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput hfull hlowest
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
              ((alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
            reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
              definition73RealAssociatedTimeDomain data.layers tau},
          ENNReal.ofReal (definition73Equation78PlusBottomWeight hlowest labels tau fA
            initialLinks (definition73BottomClockOriginMeasurableEquiv origin
              ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
                hWF.lineEndWellFormed labels d).symm initial)))
          ∂(volume : Measure (Configuration d data.incidence.lineCount)) := by
  dsimp only
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd =>
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
        (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ => PhasePoint d)
          (fun _ => inferInstance)))) same
  have literal := schedule.definition73FullRegularAssociatedLIntegral_equation78Plus
    hfull hlowest labels tau fA initialLinks presentations
  rw [bottomVolume] at literal
  rw [literal]
  congr 1
  have events := hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon
    (definition73RealAssociatedTimeDomain data.layers tau) (fun _ member => member) schedule
  rw [← Measure.restrict_congr_set events]
  exact hWF.section5_bottomWeight_reductionExistence_eq_alexanderReplaySupport
    hd hlowest labels presentations tau hepsilon onlyC
    (definition73RealAssociatedTimeDomain data.layers tau) (fun _ member => member) schedule
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
    (fun bottom => ENNReal.ofReal
      (definition73Equation78PlusBottomWeight hlowest labels tau fA initialLinks bottom))
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73Equation78PlusBottomWeight hlowest labels tau fA initialLinks))


/-- The full-C regular associated integral of the user-approved PLUS (7.8)
input equals the raw output-fiber integral with its original support and
unchanged epsilon factor. The explicit clock chart remains in the weight. -/
theorem section5FullRegularAssociatedLIntegral_equation78Plus_rawFiber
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
      (definition73Equation78PlusBottomWeight lowest labels tau fA initialLinks
        (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm initial)))
    schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ output, ∑' initial :
          {initial // replay.flowMap (associatedTransportTime data tau.1) initial = output},
            support.indicator weight initial.1 := by
  dsimp only
  rw [wf.section5FullRegularAssociatedLIntegral_equation78Plus_alexanderReplaySupport
    dimension full lowest labels presentations tau positive allC schedule fA initialLinks]
  congr 1
  have weightMeasurable : Measurable (fun initial => ENNReal.ofReal
      (definition73Equation78PlusBottomWeight lowest labels tau fA initialLinks
        (definition73BottomClockOriginMeasurableEquiv
          (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm initial)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_definition73Equation78PlusBottomWeight lowest labels tau fA initialLinks).comp
        ((definition73BottomClockOriginMeasurableEquiv _).measurable.comp
          (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            wf.lineEndWellFormed labels d).symm.measurable))
  exact (wf.section5_lintegral_rawFiber_reductionSupport dimension lowest labels presentations
    tau positive allC (definition73RealAssociatedTimeDomain data.layers tau)
    (fun _ member => member) schedule
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
    (associatedTransportTime data tau.1) _ weightMeasurable.aemeasurable).2.symm


/-- On the original lowest-layer-one family, the approved (7.8) regular
integral is the actual replay fiber integral of the EXISTING |Q| with the
original reduction-support indicator and epsilon prefactor. -/
theorem section5FullRegularAssociatedLIntegral_equation78Plus_rawFiber_absoluteInput
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (dimension : 2 ≤ d)
    (full : data.IsFull) (lowest : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (allC : data.IsCMolecule) (schedule : data.incidence.Definition73AtomLinearization)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon) :
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    let support := {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
      (replay.trajectory initial) tau.1,
      reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
        definition73RealAssociatedTimeDomain data.layers tau}
    schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full (lowest.symm.le)
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ output, ∑' initial :
          {initial // replay.flowMap (associatedTransportTime data tau.1) initial = output},
            support.indicator
              (fun initial => ENNReal.ofReal
                (absoluteAssociatedInputQ (lowest.symm.le) labels tau fA initialLinks initial)) initial.1 := by
  have original := wf.section5FullRegularAssociatedLIntegral_equation78Plus_rawFiber
    dimension full (lowest.symm.le) labels presentations tau positive allC schedule fA initialLinks
  dsimp only at original ⊢
  simpa only [definition73Equation78Plus_initialWeight_eq_absoluteAssociatedInputQ
    lowest positive] using original

end
end Boltzmann.Molecule.MoleculeData.WellFormed
