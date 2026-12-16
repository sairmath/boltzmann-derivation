module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoAE
public import Boltzmann.Molecule.Definition73ReductionExistenceIntegral

/-!
# Repeated segment intersections have zero actual regular measure

Proposition 10.4(2), printed pages 96--97, can be used in the actual
Definition 7.3 regular integral: molecules violating it have zero measure
on every measurable time restriction within the original whole domain.
The proof uses the established original-bottom pushforward and the proved
uniform nullity of actual reduction existence. It applies to the actual
singular measure, not to ambient time volume. Zero mass implies zero for
every nonnegative or Bochner integral, without integrability assumptions.

Fullness occurs only in the original full-star coordinate consequence.
Positive diameter, dimension at least two, positive lowest layer, the
existing normalized line labeling and branch presentations are the original
physical assembly inputs. No no-repeat, time-injectivity, nongrazing,
unit-fiber-mass or physical-indicator premise is assumed. Nonzero measure
is needed only when extracting a static property of the molecule itself.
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

/-- Violating Proposition 10.4(2) makes the actual all-edge regular joint
measure zero on every original measurable subdomain of the whole domain. -/
theorem definition73ScheduledRegularJointMeasure_restrict_eq_zero_of_not_noTwoOvSegments
    (failure : ¬ data.incidence.NoTwoOvSegments) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
      (Prod.snd ⁻¹' timeSet) = 0 := by
  have readerMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence ↦
        definition73BottomEndPhaseRestriction state.1) :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  apply (Measure.map_eq_zero_iff readerMeasurable.aemeasurable).mp
  rw [hWF.definition73ScheduledRegularJointMeasure_restrict_map_bottom_eq_reductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas]
  apply Measure.restrict_eq_zero.mpr
  exact schedule.volume_definition73AssociatedReductionTimeBottomSet_eq_zero_of_not_noTwoOvSegments
    hWF.linePathWellFormed presentations (by omega) hepsilon tau timeSet failure

/-- The same zero-contribution statement on the unchanged original
full-star phase and real-time carrier, under its actual regular measure. -/
theorem definition73FullRegularAssociatedMeasure_restrict_eq_zero_of_not_noTwoOvSegments
    (hfull : data.incidence.IsFull) (failure : ¬ data.incidence.NoTwoOvSegments) :
    (schedule.definition73FullRegularAssociatedMeasure (d := d)
      hfull hWF.linePathWellFormed presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet) = 0 := by
  apply Measure.restrict_eq_zero.mpr
  rw [hWF.definition73FullRegularAssociatedMeasure_apply_time_eq_reductionExistence
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas hfull]
  exact schedule.volume_definition73AssociatedReductionTimeBottomSet_eq_zero_of_not_noTwoOvSegments
    hWF.linePathWellFormed presentations (by omega) hepsilon tau timeSet failure

/-- Nonzero actual regular joint measure is sufficient to discharge the
physical structural input; no chosen trajectory is needed. -/
theorem noTwoOvSegments_of_definition73ScheduledRegularJointMeasure_restrict_ne_zero
    (nonzero : (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon).restrict (Prod.snd ⁻¹' timeSet) ≠ 0) :
    data.incidence.NoTwoOvSegments := by
  by_contra failure
  exact nonzero
    (hWF.definition73ScheduledRegularJointMeasure_restrict_eq_zero_of_not_noTwoOvSegments
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas failure)

/-- Nonzero mass in original full associated coordinates gives the same
literal maximal-ov-segment property. Fullness is a coordinate requirement. -/
theorem noTwoOvSegments_of_definition73FullRegularAssociatedMeasure_restrict_ne_zero
    (hfull : data.incidence.IsFull)
    (nonzero : (schedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull hWF.linePathWellFormed presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet) ≠ 0) :
    data.incidence.NoTwoOvSegments := by
  by_contra failure
  exact nonzero
    (hWF.definition73FullRegularAssociatedMeasure_restrict_eq_zero_of_not_noTwoOvSegments
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas hfull failure)

/-- Every nonnegative observable, including infinite-valued ones, has
zero original full-coordinate contribution for a repeated-segment molecule. -/
theorem setLIntegral_definition73FullRegularAssociatedMeasure_eq_zero_of_not_noTwoOvSegments
    (hfull : data.incidence.IsFull) (failure : ¬ data.incidence.NoTwoOvSegments)
    (observable : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ∫⁻ state in Prod.snd ⁻¹' timeSet, observable state
      ∂schedule.definition73FullRegularAssociatedMeasure
        hfull hWF.linePathWellFormed presentations epsilon = 0 := by
  rw [hWF.definition73FullRegularAssociatedMeasure_restrict_eq_zero_of_not_noTwoOvSegments
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas hfull failure]
  exact lintegral_zero_measure _

/-- The Bochner integral also vanishes under the original actual measure;
there is no assumed integrability or replacement of the measure by volume. -/
theorem setIntegral_definition73FullRegularAssociatedMeasure_eq_zero_of_not_noTwoOvSegments
    (hfull : data.incidence.IsFull) (failure : ¬ data.incidence.NoTwoOvSegments)
    (observable : Definition73RealAssociatedVariables d data.incidence → ℝ) :
    ∫ state in Prod.snd ⁻¹' timeSet, observable state
      ∂schedule.definition73FullRegularAssociatedMeasure
        hfull hWF.linePathWellFormed presentations epsilon = 0 := by
  rw [hWF.definition73FullRegularAssociatedMeasure_restrict_eq_zero_of_not_noTwoOvSegments
    hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas hfull failure]
  exact integral_zero_measure _

end

end Boltzmann.Molecule.MoleculeData.WellFormed
