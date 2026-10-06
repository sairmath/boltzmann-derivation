module

public import Boltzmann.Molecule.Definition73FixedBottomGlobalJacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual fixed-bottom global printed change of variables

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the fixed-bottom coordinate integrations of Proposition 7.5, printed
pages 64--67. The existing fixed-bottom printed map transports ordinary
atom-output phase-pair/time volume, weighted once by the product of the
actual radial fluxes, to ordinary volume on its image. The same Jacobian
gives the exact lower-integral formula for arbitrary nonnegative tests.

The set is any measurable subset of the exact strict-stratum preimage;
neither a product-set restriction nor a contact-radius equation is assumed.
All incoming pairs still come from the inverse-chart shared state with
the given bottom tuple. The literal atom-indexed product volume is used
on both sides; its Haar and sigma-finite properties are derived from the
existing Euclidean/product volumes, with no changed normalization.

The bottom tuple remains a parameter. These are ambient volume identities,
not bottom integration, a substitution of incoming-position volume under
a singular prefix, or an equality with a singular regular history measure.
Every real diameter, natural dimension, actual bottom end and empty-atom
case is retained. No global residual-Dirac comparison, physical indicator,
grazing nullity or associated Delta identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private instance fixedBottomLocalOutputVolume_sigmaFinite {d : ℕ} :
    SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    infer_instance
  change SigmaFinite
    ((volume : Measure (PhasePoint d × PhasePoint d)).prod (volume : Measure ℝ))
  infer_instance

private instance fixedBottomLocalOutputVolume_isAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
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
  exact Measure.prod.instIsAddHaarMeasure
    (volume : Measure (PhasePoint d × PhasePoint d)) (volume : Measure ℝ)

private instance fixedBottomAtomOutputVolume_sigmaFinite {M : RawIncidence} {d : ℕ} :
    SigmaFinite (Measure.pi fun _ : M.Atom ↦
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  exact Measure.pi.sigmaFinite _

private instance fixedBottomAtomOutputVolume_isAddHaar {M : RawIncidence} {d : ℕ} :
    Measure.IsAddHaarMeasure
      (Measure.pi fun _ : M.Atom ↦
        (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  letI : MeasurableAdd (PhasePoint d) := by
    change MeasurableAdd (Position d × Velocity d)
    infer_instance
  letI : MeasurableAdd (PhasePoint d × PhasePoint d) := by infer_instance
  letI : MeasurableAdd (Definition73LocalPhaseTimeOutput d) := by
    change MeasurableAdd ((PhasePoint d × PhasePoint d) × ℝ)
    infer_instance
  exact Measure.pi.isAddHaarMeasure _

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The actual global map at fixed bottom transports literal atom-output
volume weighted by the exact product Jacobian to literal volume on its image. -/
theorem map_definition73FixedBottomPrintedResidual_radialFlux_volume
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {event : Set (M.Atom → Definition73LocalPhaseTimeOutput d)} (hevent : MeasurableSet event)
    (hstrict : event ⊆ definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :
    Measure.map (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
      (((Measure.pi fun _ : M.Atom ↦
        (volume : Measure (Definition73LocalPhaseTimeOutput d))).restrict event).withDensity (fun outputs ↦
        ∏ atom : M.Atom,
          let incoming := (presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)).1
          definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) (outputs atom).2)) =
      (Measure.pi fun _ : M.Atom ↦
        (volume : Measure (Definition73LocalPhaseTimeOutput d))).restrict
        (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom '' event) := by
  have hderivative := fun outputs (houtputs : outputs ∈ event) ↦
    (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs (hstrict houtputs)).hasFDerivAt.hasFDerivWithinAt
        (s := event)
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar
    (Measure.pi fun _ : M.Atom ↦
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
    hevent.nullMeasurableSet hderivative
    ((injOn_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom).mono hstrict)
  rw [← hmap]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hevent] with outputs houtputs
  exact (schedule.ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
    hpath presentations epsilon bottom outputs (hstrict houtputs)).symm

/-- The exact fixed-bottom nonnegative integral formula holds for every
test, including nonmeasurable tests and infinite values, as in the Jacobian API. -/
theorem lintegral_definition73FixedBottomPrintedResidual_radialFlux
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {event : Set (M.Atom → Definition73LocalPhaseTimeOutput d)} (hevent : MeasurableSet event)
    (hstrict : event ⊆ definition73FixedBottomPrintedStrictStratum hpath presentations bottom)
    (test : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ≥0∞) :
    ∫⁻ residual in
        definition73FixedBottomPrintedResidual hpath presentations epsilon bottom '' event,
        test residual ∂(Measure.pi fun _ : M.Atom ↦
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) =
      ∫⁻ outputs in event,
        (∏ atom : M.Atom,
          let incoming := (presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)).1
          definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) (outputs atom).2) *
          test (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs)
        ∂(Measure.pi fun _ : M.Atom ↦
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  have hderivative := fun outputs (houtputs : outputs ∈ event) ↦
    (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs (hstrict houtputs)).hasFDerivAt.hasFDerivWithinAt
        (s := event)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (Measure.pi fun _ : M.Atom ↦
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) hevent hderivative
    ((injOn_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom).mono hstrict)]
  exact setLIntegral_congr_fun hevent fun outputs houtputs ↦ by
    rw [schedule.ofReal_abs_det_fderiv_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs (hstrict houtputs)]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
