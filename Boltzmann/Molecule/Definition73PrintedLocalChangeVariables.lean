module

public import Boltzmann.Molecule.Definition73PrintedLocalJacobian

/-!
# Actual phase-and-time change of variables for the printed residuals

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4) and the local
integrations of Proposition 7.5, printed pages 64--67. At fixed actual
incoming phases, the literal printed vector residuals and separation radius
form an injective differentiable map on the strict incoming stratum.
Its actual Jacobian gives the exact ambient phase-pair/time-volume transport,
with the original radial flux appearing once as the density.

Both identities hold on every measurable subset of that strict stratum,
without assuming a product subset or a contact-radius equation. Incoming
phases are parameters, not newly integrated independent variables. This is
ordinary outgoing-phase/time volume, not the singular regular joint law or
an incoming-position volume substituted under an earlier singular prefix.
Every real diameter and natural dimension remains. No global residual-Dirac
comparison, grazing-null claim, fixed-end disintegration or physical-indicator
identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private instance printedPhaseTimeVolume_isAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure ((PhasePoint d × PhasePoint d) × ℝ)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    exact Measure.prod.instIsAddHaarMeasure
      (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d))
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  change Measure.IsAddHaarMeasure
    ((volume : Measure (PhasePoint d × PhasePoint d)).prod (volume : Measure ℝ))
  infer_instance

/-- The exact local printed coordinates push actual outgoing-phase/time
volume weighted by radial flux to actual volume on their image. -/
theorem map_definition73PrintedPhaseRadiusCoordinates_radialFlux_volume {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set ((PhasePoint d × PhasePoint d) × ℝ)} (hevent : MeasurableSet event)
    (hstrict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming)
      ((volume.restrict event).withDensity (fun output ↦
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2)) =
      volume.restrict (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming '' event) := by
  have hderivative := fun output (houtput : output ∈ event) ↦
    (differentiableAt_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming
      output (hstrict houtput)).hasFDerivAt.hasFDerivWithinAt (s := event)
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure ((PhasePoint d × PhasePoint d) × ℝ))
    hevent.nullMeasurableSet hderivative
    ((injOn_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming).mono hstrict)
  rw [← hmap]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hevent] with output houtput
  exact (ofReal_abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates
    kind epsilon incoming output (hstrict houtput)).symm

/-- The exact local nonnegative integral formula needs no measurability or
finiteness premise on its test; the actual Jacobian theorem supplies it. -/
theorem lintegral_definition73PrintedPhaseRadiusCoordinates_radialFlux {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set ((PhasePoint d × PhasePoint d) × ℝ)} (hevent : MeasurableSet event)
    (hstrict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (test : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ residual in definition73PrintedPhaseRadiusCoordinates kind epsilon incoming '' event,
        test residual =
      ∫⁻ output in event,
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) output.2 *
            test (definition73PrintedPhaseRadiusCoordinates kind epsilon incoming output) := by
  have hderivative := fun output (houtput : output ∈ event) ↦
    (differentiableAt_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming
      output (hstrict houtput)).hasFDerivAt.hasFDerivWithinAt (s := event)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ((PhasePoint d × PhasePoint d) × ℝ)) hevent hderivative
    ((injOn_definition73PrintedPhaseRadiusCoordinates kind epsilon incoming).mono hstrict)]
  exact setLIntegral_congr_fun hevent fun output houtput ↦ by
    rw [ofReal_abs_det_fderiv_definition73PrintedPhaseRadiusCoordinates
      kind epsilon incoming output (hstrict houtput)]

end

end Boltzmann.Molecule
