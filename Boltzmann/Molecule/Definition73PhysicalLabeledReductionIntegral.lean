module

public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionExistence
public import Boltzmann.Molecule.Definition73ReductionExistenceIntegral
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates

/-!
# Actual labeled reduction-existence integrals in physical initial coordinates

Locked source: arXiv:2408.07818v3, Definitions 3.3, 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3 and Proposition 7.5, printed pages 26--28,
32--33 and 64--67. The actual regular joint measure restricted to a
measurable original time set in the WHOLE real domain is mapped to
physical initial coordinates by the inverse EXISTING bottom-clock map,
followed by the EXISTING normalized bottom chart.

Its pushforward is ordinary physical configuration volume restricted to
actual associated-reduction existence with the SAME supplied induced
labeling and the SAME original time event. The proof combines the genuine
original-bottom pushforward, an actual measure-preserving equivalence,
and the proved AE equality of these actual events. The restriction-map
identity for measurable equivalences holds for arbitrary sets; no Borel
existential projection or measurable selection of reductions is asserted.

The clock inverse transports original phases by PLUS the fixed origin.
All original lines and empty ends remain, and measurable nonnegative
weights and their integrals may be infinite. There is no changed reference
volume, normalization, fullness assumption, prescribed-trajectory
indicator identity or identification of the separate printed input signs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)

include hWF hd hlowest labels presentations hepsilon hsub hmeas

/-- The actual time-restricted regular joint measure, read in physical
initial coordinates, is ordinary volume restricted to actual reduction
existence with the supplied induced labeling, not prescribed dynamics. -/
theorem definition73ScheduledRegularJointMeasure_restrict_map_initial_eq_labeledReductionExistence :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet)).map
          (fun state ↦ definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            hWF.lineEndWellFormed labels d
            ((definition73BottomClockOriginMeasurableEquiv origin).symm
              (definition73BottomEndPhaseRestriction state.1))) =
      (volume : Measure (Configuration d data.incidence.lineCount)).restrict
        (definition73PhysicalLabeledReductionTimeSet data epsilon tau labels timeSet) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let coordinate : Definition73BottomEndPhaseConfiguration d data.incidence ≃ᵐ
      Configuration d data.incidence.lineCount :=
    (definition73BottomClockOriginMeasurableEquiv origin).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        hWF.lineEndWellFormed labels d)
  have readerMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence ↦
        definition73BottomEndPhaseRestriction state.1) :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have backward : MeasurePreserving coordinate.symm
      (volume : Measure (Configuration d data.incidence.lineCount))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
    measurePreserving_definition73PhysicalInitialBottom hWF.lineEndWellFormed labels origin
  have restriction := coordinate.symm.restrict_map
    (volume : Measure (Configuration d data.incidence.lineCount))
    (definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet)
  rw [backward.map_eq] at restriction
  have physicalEvent :
      definition73PhysicalLabeledReductionTimeSet data epsilon tau labels timeSet =ᵐ[
        (volume : Measure (Configuration d data.incidence.lineCount))]
      coordinate.symm ⁻¹' definition73AssociatedReductionTimeBottomSet
        data epsilon tau timeSet :=
    hWF.definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule
  change ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
      (Prod.snd ⁻¹' timeSet)).map
        (coordinate ∘ (fun state ↦ definition73BottomEndPhaseRestriction state.1)) = _
  rw [← Measure.map_map coordinate.measurable readerMeasurable,
    hWF.definition73ScheduledRegularJointMeasure_restrict_map_bottom_eq_reductionExistence
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas,
    restriction, MeasurableEquiv.map_map_symm]
  exact Measure.restrict_congr_set physicalEvent.symm

/-- Every measurable ENNReal weight of the exact physical initial
coordinates has the same integral over actual labeled reduction existence;
neither finite mass nor integrability nor a chosen trajectory is required. -/
theorem setLIntegral_definition73ScheduledRegularJointMeasure_initialWeight_labeledReductionExistence
    (weight : Configuration d data.incidence.lineCount → ℝ≥0∞)
    (hweight : Measurable weight) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∫⁻ state in Prod.snd ⁻¹' timeSet,
        weight (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          hWF.lineEndWellFormed labels d
          ((definition73BottomClockOriginMeasurableEquiv origin).symm
            (definition73BottomEndPhaseRestriction state.1)))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet data epsilon tau labels timeSet,
        weight initial ∂(volume : Measure (Configuration d data.incidence.lineCount)) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  have readerMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence ↦
        definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          hWF.lineEndWellFormed labels d
          ((definition73BottomClockOriginMeasurableEquiv origin).symm
            (definition73BottomEndPhaseRestriction state.1))) :=
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels d).measurable.comp
      ((definition73BottomClockOriginMeasurableEquiv origin).symm.measurable.comp
        (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst))
  calc
    _ = ∫⁻ initial, weight initial
        ∂(((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          (Prod.snd ⁻¹' timeSet)).map
            (fun state ↦ definition73BottomEndToNormalizedConfigurationMeasurableEquiv
              hWF.lineEndWellFormed labels d
              ((definition73BottomClockOriginMeasurableEquiv origin).symm
                (definition73BottomEndPhaseRestriction state.1)))) :=
      (lintegral_map hweight readerMeasurable).symm
    _ = _ := by
      rw [hWF.definition73ScheduledRegularJointMeasure_restrict_map_initial_eq_labeledReductionExistence
        hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas]

end

end Boltzmann.Molecule.MoleculeData.WellFormed
