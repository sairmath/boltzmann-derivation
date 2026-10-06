module

public import Boltzmann.Molecule.ActualComplementResidualTransport
public import Boltzmann.Molecule.JointEventResidualTransport

/-!
# Actual complementary residual transport with all bottom phases retained

Locked source: Definition 7.3 and Proposition 7.5, printed pp.64--67,
and Proposition 8.14 / Remark 8.15, printed pp.72--74.

The fixed-bottom event law is integrated over the SAME original bottom
volume. An arbitrary joint event may couple every bottom and complementary
coordinate. Its sections inherit strictness and measurability; the actual
joint strict embedding supplies the exact measurable image. The density is
the original radial Jacobian product at the SAME causal decoded outputs.

No fiber law, image regularity, Jacobian identity, source support or
integrability premise is supplied. All real epsilon, natural dimensions,
empty strata, empty schedules and original bottom labels are retained.
This is an exact native-volume transport, not a physical Delta or contact
identification and not an off-contact replacement by printed epsilon flux.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointComplementResidualTransport

open Classical MeasureTheory Set
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualComplementResidualEmbedding
open ActualComplementResidualTransport JointEventResidualTransport
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual bottom-preserving residual transports its full radial
Jacobian on every jointly measurable strict event in the native product
volume. All section laws and exact-image measurability are derived. -/
theorem map_joint_reducedResidual_radialJacobian_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d))
    (measurableEvent : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum schedule hpath presentations selection input.1) :
    Measure.map (fun input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d => (input.1,
        reducedResidual schedule hpath presentations selection epsilon input.1 input.2))
      ((((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
          (volume : Measure (ComplementResidual hpath presentations selection d))).restrict event).withDensity
        (fun input => definition73FixedBottomRadialJacobianProduct hpath presentations input.1
          (decodedOutputs schedule hpath presentations selection input.1 input.2))) =
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (volume : Measure (ComplementResidual hpath presentations selection d))).restrict ((fun input :
          Definition73BottomEndPhaseConfiguration d M × ComplementResidual hpath presentations selection d => (input.1,
        reducedResidual schedule hpath presentations selection epsilon input.1 input.2)) '' event) := by
  let B := Definition73BottomEndPhaseConfiguration d M
  let C := ComplementResidual hpath presentations selection d
  let phi : B → C → C := reducedResidual schedule hpath presentations selection epsilon
  let J : B × C → ℝ≥0∞ := fun input =>
    definition73FixedBottomRadialJacobianProduct hpath presentations input.1
      (decodedOutputs schedule hpath presentations selection input.1 input.2)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure C) := by
    change SigmaFinite
      ((Measure.pi fun _ : {coordinate : M.Atom × Bool //
          coordinate ∉ ActualMaskedBranchRemainder.actualConsumedMask hpath presentations selection} =>
        (volume : Measure (PhasePoint d))).prod
          (Measure.pi fun _ : M.Atom => (volume : Measure ℝ)))
    infer_instance
  have measurablePhi : Measurable (fun input : B × C => phi input.1 input.2) :=
    measurable_reducedResidual_joint schedule hpath presentations selection epsilon
  have measurableHistory : Measurable (fun input : B × C =>
      (input.1, decodedOutputs schedule hpath presentations selection input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations selection d)
  have measurableJ : Measurable J :=
    (measurable_definition73FixedBottomRadialJacobianProduct hpath presentations).comp
      (g := fun history : B × (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct hpath presentations history.1 history.2)
      (f := fun input : B × C =>
        (input.1, decodedOutputs schedule hpath presentations selection input.1 input.2))
      measurableHistory
  have measurableImage : MeasurableSet
      ((fun input : B × C => (input.1, phi input.1 input.2)) '' event) :=
    measurableSet_reducedResidual_joint_image
      schedule hpath presentations selection epsilon event measurableEvent strict
  have sectionLaw : ∀ bottom : B,
      Measure.map (phi bottom)
        (((volume : Measure C).restrict {coordinates : C | (bottom, coordinates) ∈ event}).withDensity
          (fun coordinates => J (bottom, coordinates))) =
        (volume : Measure C).restrict
          (phi bottom '' {coordinates : C | (bottom, coordinates) ∈ event}) := by
    intro bottom
    have measurableSection : MeasurableSet {coordinates : C | (bottom, coordinates) ∈ event} :=
      measurableEvent.preimage (f := fun coordinates : C => (bottom, coordinates))
        (measurable_const.prodMk measurable_id)
    exact map_reducedResidual_radialJacobian_event schedule hpath presentations selection epsilon
      bottom {coordinates : C | (bottom, coordinates) ∈ event} measurableSection
      (fun coordinates member => strict (bottom, coordinates) member)
  change Measure.map (fun input : B × C => (input.1, phi input.1 input.2))
    ((((volume : Measure B).prod (volume : Measure C)).restrict event).withDensity J) =
      ((volume : Measure B).prod (volume : Measure C)).restrict
        ((fun input : B × C => (input.1, phi input.1 input.2)) '' event)
  exact map_joint_restrict_withDensity_of_section
    (volume : Measure B) (volume : Measure C) (volume : Measure C)
    phi event J measurablePhi measurableEvent measurableJ measurableImage sectionLaw

end

end Boltzmann.Molecule.ActualJointComplementResidualTransport
