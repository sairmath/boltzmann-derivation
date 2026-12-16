module

public import Boltzmann.HardSphere.Section5AlexanderReplayReductionSupport
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# The literal regular associated input on actual selected replay support

The original equation-(7.8) input, including its printed minus shifts,
absolute density factors and exact initial-link factor, is integrated on
the original full real associated carrier. Its genuine regular integral
equals the physical-initial integral on the selected replay's own labeled
reduction support, with the unchanged epsilon prefactor.

The original bottom tuple in this physical integral is the FORWARD clock
chart of the inverse normalized initial configuration. That explicit chart
is retained inside the literal weight. It is not removed by an unsupported
identification of printed-minus and proof-plus inputs. This result concerns
full C-molecules and the regular associated measure; no unrestricted Delta,
arbitrary fixed-end identity, finiteness or Proposition 3.25 closure follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- Every measurable original bottom weight transfers to the selected
replay's own physical support. The weight is evaluated at the exact forward
clock of the inverse normalized initial chart, without changing its sign. -/
theorem section5_bottomWeight_reductionExistence_eq_alexanderReplaySupport
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (weight : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ≥0∞)
    (hweight : Measurable weight) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∫⁻ bottom in definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet,
        weight bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) =
      ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
            ((alexanderModifiedDynamicsRegularRealization hd hepsilon
              (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet},
        weight (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            hWF.lineEndWellFormed labels d).symm initial))
        ∂(volume : Measure (Configuration d data.incidence.lineCount)) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := data.incidence) origin
  have physical := hWF.section5ScheduledRegularJointMeasure_initialWeight_alexanderReplaySupport
    hd hlowest labels presentations tau hepsilon onlyC timeSet hsub schedule hmeas
    (fun initial => weight (clock (chart.symm initial)))
    (hweight.comp (clock.measurable.comp chart.symm.measurable))
  dsimp only [chart, clock, origin] at physical
  simp only [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply] at physical
  rw [hWF.setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight_reductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas weight hweight]
    at physical
  exact physical

/-- The existing literal full regular associated input has the original
epsilon prefactor and original bottom weight on the actual selected replay
support. All original atom times remain in the whole strict real domain. -/
theorem section5FullRegularAssociatedLIntegral_literalEquation78_alexanderReplaySupport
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
            (definition73FullLiteralEquation78Input hfull hlowest
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ initial in {initial | ∃ reduction : AssociatedTopologicalReduction data epsilon
              ((alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning labels)).trajectory initial) tau.1,
            reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
              definition73RealAssociatedTimeDomain data.layers tau},
          ENNReal.ofReal (definition73LiteralEquation78BottomWeight hlowest labels tau fA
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
  have literal := schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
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
      (definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks bottom))
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73LiteralEquation78BottomWeight hlowest labels tau fA initialLinks))

end

end Boltzmann.Molecule.MoleculeData.WellFormed
