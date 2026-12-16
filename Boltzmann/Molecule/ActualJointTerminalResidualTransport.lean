module

public import Boltzmann.Molecule.ActualTerminalResidualTransport
public import Boltzmann.Molecule.JointEventResidualTransport

/-!
# Actual complete-tree joint residual event transport

Locked paper: Definition 7.3 / Proposition 7.5, printed pp. 64--67,
and Proposition 8.14 / Remark 8.15 / Proposition 8.18, pp. 72--74.
The complement is that of the ACTUAL treeConsumedMask; it retains each
original remaining ordered vector, every signed clock and every bottom.

The proved actual fixed-bottom radial event law is integrated over the
SAME original bottom volume. The event may correlate all bottom and
remaining coordinates. Strict injectivity of the bottom-preserving map
follows from the actual fiber inverse, and native finite standard-Borel
coordinates give measurability of the exact joint image internally.

The full original radial Jacobian is evaluated at the SAME decoded outputs.
No fiber law, inverse, image regularity, source, integrability, or extra
sigma-finiteness premise is supplied. Real epsilon, arbitrary dimension
and empty carriers/strata are preserved. This is radial event transport,
not off-contact printed-flux identification or a profile-limit theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointTerminalResidualTransport

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalScheduleCoordinates
open ActualTerminalResidualImage ActualTerminalResidualTransport
open JointEventResidualTransport
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- Retaining the SAME bottom tuple makes the true reduced-residual map
injective on any joint strict event; its exact image is therefore measurable.
Only the event's measurability and original strictness are requested. -/
theorem measurableSet_reducedResidual_joint_image
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d data.incidence ×
      TreeResidual tree presentations d))
    (measurableEvent : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum tree schedule presentations input.1) :
    MeasurableSet ((fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
        TreeResidual tree presentations d => (input.1,
        reducedResidual tree schedule presentations epsilon input.1 input.2)) '' event) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d data.incidence) := by
    change StandardBorelSpace (data.incidence.BottomEnd → PhasePoint d)
    infer_instance
  letI : StandardBorelSpace (TreeResidual tree presentations d) := by
    change StandardBorelSpace
      ((RemainingCoordinate tree presentations → PhasePoint d) × (data.incidence.Atom → ℝ))
    infer_instance
  apply measurableSet_joint_image_of_injOn
    (reducedResidual tree schedule presentations epsilon)
    (measurable_reducedResidual_joint tree schedule presentations epsilon) measurableEvent
  rintro ⟨bottom, left⟩ hleft ⟨otherBottom, right⟩ hright equal
  have sameBottom : bottom = otherBottom := congrArg Prod.fst equal
  subst otherBottom
  have sameCoordinate := (injOn_reducedResidual
    tree schedule presentations epsilon bottom)
      (strict (bottom, left) hleft) (strict (bottom, right) hright) (congrArg Prod.snd equal)
  exact Prod.ext rfl sameCoordinate

/-- Genuine native-volume transport of the whole radial density on every
jointly measurable strict event. Every fixed-bottom section law and the
exact joint image's measurability are derived from the actual original maps. -/
theorem map_joint_reducedResidual_radialJacobian_event
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d data.incidence ×
      TreeResidual tree presentations d))
    (measurableEvent : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum tree schedule presentations input.1) :
    Measure.map (fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
        TreeResidual tree presentations d => (input.1,
        reducedResidual tree schedule presentations epsilon input.1 input.2))
      ((((volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).prod
          (volume : Measure (TreeResidual tree presentations d))).restrict event).withDensity
        (fun input => definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations input.1
          (decodedOutputs tree schedule presentations input.1 input.2))) =
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).prod
        (volume : Measure (TreeResidual tree presentations d))).restrict
          ((fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
            TreeResidual tree presentations d => (input.1,
            reducedResidual tree schedule presentations epsilon input.1 input.2)) '' event) := by
  let B := Definition73BottomEndPhaseConfiguration d data.incidence
  let U := TreeResidual tree presentations d
  let phi : B → U → U := reducedResidual tree schedule presentations epsilon
  let J : B × U → ℝ≥0∞ := fun input =>
    definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations input.1
      (decodedOutputs tree schedule presentations input.1 input.2)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure U) := by
    change SigmaFinite
      ((Measure.pi fun _ : RemainingCoordinate tree presentations =>
        (volume : Measure (PhasePoint d))).prod
          (Measure.pi fun _ : data.incidence.Atom => (volume : Measure ℝ)))
    infer_instance
  have measurablePhi : Measurable (fun input : B × U => phi input.1 input.2) :=
    measurable_reducedResidual_joint tree schedule presentations epsilon
  have measurableHistory : Measurable (fun input : B × U =>
      (input.1, decodedOutputs tree schedule presentations input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs tree schedule presentations)
  have measurableJ : Measurable J :=
    (measurable_definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations).comp
      (g := fun history : B × (data.incidence.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations history.1 history.2)
      (f := fun input : B × U =>
        (input.1, decodedOutputs tree schedule presentations input.1 input.2))
      measurableHistory
  have measurableImage : MeasurableSet
      ((fun input : B × U => (input.1, phi input.1 input.2)) '' event) :=
    measurableSet_reducedResidual_joint_image
      tree schedule presentations epsilon event measurableEvent strict
  have sectionLaw : ∀ bottom : B,
      Measure.map (phi bottom)
        (((volume : Measure U).restrict {coordinates : U | (bottom, coordinates) ∈ event}).withDensity
          (fun coordinates => J (bottom, coordinates))) =
        (volume : Measure U).restrict
          (phi bottom '' {coordinates : U | (bottom, coordinates) ∈ event}) := by
    intro bottom
    have measurableSection : MeasurableSet {coordinates : U | (bottom, coordinates) ∈ event} :=
      measurableEvent.preimage (f := fun coordinates : U => (bottom, coordinates))
        (measurable_const.prodMk measurable_id)
    exact map_reducedResidual_radialJacobian_event tree schedule presentations epsilon
      bottom {coordinates : U | (bottom, coordinates) ∈ event} measurableSection
      (fun coordinates member => strict (bottom, coordinates) member)
  change Measure.map (fun input : B × U => (input.1, phi input.1 input.2))
    ((((volume : Measure B).prod (volume : Measure U)).restrict event).withDensity J) =
      ((volume : Measure B).prod (volume : Measure U)).restrict
        ((fun input : B × U => (input.1, phi input.1 input.2)) '' event)
  exact map_joint_restrict_withDensity_of_section
    (volume : Measure B) (volume : Measure U) (volume : Measure U)
    phi event J measurablePhi measurableEvent measurableJ measurableImage sectionLaw

end

end Boltzmann.Molecule.ActualJointTerminalResidualTransport
