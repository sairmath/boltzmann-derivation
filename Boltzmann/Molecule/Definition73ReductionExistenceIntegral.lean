module

public import Boltzmann.Molecule.Definition73AlmostEverywhereReductionBottomEvent
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Definition73FullRegularTimeEventMeasure

/-!
# Actual reduction-existence integrals over original bottom phases

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
especially proof part 1 and equation (7.10), printed pages 64--67.
The actual regular joint measure restricted to an original measurable
time event in the WHOLE real domain has bottom pushforward equal to
ordinary ALL-bottom volume restricted to the EXISTING actual associated-
reduction existence event. The equality uses the proved AE comparison
of that event with complete regular extension, not a new event definition.

The actual existence event is only known to be null measurable. Equality
of restrictions follows from AE equality of sets and does not require a
Borel existential projection or a measurable choice of reductions. The
two finite enumerations of the SAME original bottom carrier are explicitly
identified in ordinary product volume, without rescaling either measure.

Measurable nonnegative bottom weights and their integrals may be infinite.
Only the last theorem requires fullness, to use the genuine original
full-star phase/all-real-time associated carrier. All bottom ends,
including empty ends, and every original time coordinate remain.

These are associated-reduction EXISTENCE identities, not identification
with molecule-prescribed dynamics, the physical indicator in (3.8), the
printed Q weight, arbitrary fixed-end integration, the full Delta, or
Proposition 7.5. No time-tie or nongrazing restriction is added to the event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical MeasureTheory Set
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

/-- The literal bottom pushforward of the actual time-restricted regular
joint measure is ordinary bottom volume restricted to actual reduction
EXISTENCE, without tie or grazing restrictions on that existing event. -/
theorem definition73ScheduledRegularJointMeasure_restrict_map_bottom_eq_reductionExistence :
    ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet)).map
          (fun state ↦ definition73BottomEndPhaseRestriction state.1) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        (definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet) := by
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
        (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have regular := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    (d := d) hWF.linePathWellFormed presentations epsilon (Prod.snd ⁻¹' timeSet)
      (hmeas.preimage measurable_snd)
  rw [bottomVolume] at regular
  exact regular.trans (Measure.restrict_congr_set
    (hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule).symm)

/-- The exact bottom-only ENNReal weight integral over the original time
event is its ordinary bottom set integral over actual reduction existence.
Neither finite mass nor integrability is assumed. -/
theorem setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight_reductionExistence
    (weight : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ≥0∞)
    (hweight : Measurable weight) :
    ∫⁻ state in Prod.snd ⁻¹' timeSet,
        weight (definition73BottomEndPhaseRestriction state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom in definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet,
        weight bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  have readerMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence ↦
        definition73BottomEndPhaseRestriction state.1) :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  calc
    _ = ∫⁻ bottom, weight bottom
        ∂(((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          (Prod.snd ⁻¹' timeSet)).map
            (fun state ↦ definition73BottomEndPhaseRestriction state.1)) :=
      (lintegral_map hweight readerMeasurable).symm
    _ = _ := by
      rw [hWF.definition73ScheduledRegularJointMeasure_restrict_map_bottom_eq_reductionExistence
        hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas]

/-- On the original FULL-star/all-real-time regular associated carrier,
the unchanged time event has precisely the ordinary bottom volume of
actual reduction existence. Possible infinite values are retained. -/
theorem definition73FullRegularAssociatedMeasure_apply_time_eq_reductionExistence
    (hfull : data.incidence.IsFull) :
    schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hWF.linePathWellFormed presentations epsilon (Prod.snd ⁻¹' timeSet) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
        (definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet) := by
  have bottomVolume :
      (letI : Fintype data.incidence.BottomEnd := Fintype.ofFinite data.incidence.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
    have same : Fintype.ofFinite data.incidence.BottomEnd =
        Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype data.incidence.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d data.incidence) from
      @volume (Definition73BottomEndPhaseConfiguration d data.incidence)
        (@MeasureSpace.pi data.incidence.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have regular := schedule.definition73FullRegularAssociatedMeasure_apply_time
    (d := d) hfull hWF.linePathWellFormed presentations epsilon timeSet hmeas
  rw [bottomVolume] at regular
  exact regular.trans (measure_congr
    (hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule).symm)

end

end Boltzmann.Molecule.MoleculeData.WellFormed
