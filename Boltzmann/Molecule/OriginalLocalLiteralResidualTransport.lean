module

public import Boltzmann.Molecule.Definition73PrintedLocalChangeVariables
public import Boltzmann.Molecule.Definition73PrintedResidualDirac
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Original full local change of variables in literal residual coordinates

Locked paper: Definition 7.3 (7.3)--(7.4), proof of Proposition 7.5,
and Proposition 8.14 (8.5)--(8.6), printed pp.64--67 and 72--74.
The existing full local phase/radius Jacobian theorem is reused verbatim.
Only the scalar-one radius-minus-epsilon translation is composed with it.
At C atoms the actual consumed mask is empty, so this full local theorem
is the analytic input for the unconsumed ordered phase pair.

Every measurable joint phase/time subevent of the strict incoming stratum
is allowed, not just product events. All natural dimensions, real epsilon,
and empty strata remain. Radial flux, rather than printed flux off contact,
weights the one original clock. No global causal source law is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalLocalLiteralResidualTransport

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Translation of only the original radius has coefficient one in the
native ordered phase-pair/scalar volume. -/
theorem measurePreserving_radiusResidual (epsilon : ℝ) :
    MeasurePreserving (definition73PrintedRadiusResidualMeasurableEquiv (d := d) epsilon)
      (volume : Measure (Definition73LocalPhaseTimeOutput d)) volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  exact (MeasurePreserving.id (volume : Measure (PhasePoint d × PhasePoint d))).prod
    (measurePreserving_sub_right (volume : Measure ℝ) epsilon)

/-- The actual local vector residuals together with radius-minus-epsilon
have the existing radial Jacobian on every measurable strict subevent.
The incoming phases remain fixed parameters, not independent variables. -/
theorem map_literalResidual_radialFlux_volume
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set (Definition73LocalPhaseTimeOutput d)} (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (fun output : Definition73LocalPhaseTimeOutput d =>
        definition73PrintedRadiusResidualMeasurableEquiv epsilon
          (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output))
      ((volume.restrict event).withDensity (fun output =>
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2)) =
      volume.restrict ((fun output : Definition73LocalPhaseTimeOutput d =>
        definition73PrintedRadiusResidualMeasurableEquiv epsilon
          (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output)) '' event) := by
  let shift := definition73PrintedRadiusResidualMeasurableEquiv (d := d) epsilon
  let coordinates := definition73PrintedPhaseRadiusCoordinates kind epsilon incoming
  have coordinatesMeasurable : Measurable coordinates :=
    Measurable.comp
      (g := fun input : (PhasePoint d × PhasePoint d) × Definition73LocalPhaseTimeOutput d =>
        definition73PrintedPhaseRadiusCoordinates kind epsilon input.1 input.2)
      (f := fun output : Definition73LocalPhaseTimeOutput d => (incoming, output))
      (measurable_definition73PrintedPhaseRadiusCoordinates kind epsilon)
      ((measurable_const : Measurable
        (fun _ : Definition73LocalPhaseTimeOutput d => incoming)).prodMk measurable_id)
  have shiftRestricted := shift.restrict_map
    (volume : Measure (Definition73LocalPhaseTimeOutput d)) (shift '' (coordinates '' event))
  rw [shift.injective.preimage_image,
    (measurePreserving_radiusResidual (d := d) epsilon).map_eq] at shiftRestricted
  calc
    _ = Measure.map shift (Measure.map coordinates
        ((volume.restrict event).withDensity (fun output =>
          definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2))) := by
      exact (Measure.map_map (g := shift) (f := coordinates)
        shift.measurable coordinatesMeasurable).symm
    _ = Measure.map shift (volume.restrict (coordinates '' event)) := by
      rw [map_definition73PrintedPhaseRadiusCoordinates_radialFlux_volume
        kind epsilon incoming measurable strict]
    _ = _ := by
      simpa only [Set.image_image, Function.comp_def] using shiftRestricted.symm

end

end Boltzmann.Molecule.OriginalLocalLiteralResidualTransport
