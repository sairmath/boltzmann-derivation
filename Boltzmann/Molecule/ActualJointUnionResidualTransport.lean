module

public import Boltzmann.Molecule.ActualUnionResidualTransport
public import Boltzmann.Molecule.JointEventResidualTransport

/-!
# Actual union residual transport with every original bottom retained


Locked source: Definition 7.3 / Proposition 7.5, printed pp.64--67,
and Definition 8.12 / Proposition 8.14 / Remark 8.15, pp.71--74.
The union is the union of two ORIGINAL consumed masks, not the consumed
mask of the union of atom selections.

The actual strict fixed-bottom event law is integrated over the SAME
original bottom volume. The event may couple every bottom and every
remaining phase/time coordinate. The joint map retains the entire bottom
tuple, so its strict injectivity follows from the proved actual fiber
inverse and complementary projection. Finite native standard-Borel
coordinates then give the exact joint image's measurability internally.
The density is the complete original radial Jacobian product evaluated
at the SAME actual decoded outputs, including every original signed clock.

No fiber law, inverse, image regularity, Jacobian equality, source support
or integrability premise is supplied. All real epsilon, dimensions, empty
strata, empty schedules and fixed/empty ends remain. This is native radial
event transport, not an off-contact printed-flux identification, source
disintegration, physical Delta claim or profile-limit result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointUnionResidualTransport

open Classical MeasureTheory Set
open UnionScheduleCoordinates UnionComplementVectorCoordinates
open ActualUnionResidualImage ActualUnionResidualTransport
open JointEventResidualTransport
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Retaining the SAME bottom tuple makes the true reduced-residual map
injective on any joint strict event; its exact image is therefore measurable.
Only the event's measurability and original strictness are requested. -/
theorem measurableSet_reducedResidual_joint_image
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)
    (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d))
    (measurableEvent : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum schedule hpath presentations first second input.1) :
    MeasurableSet ((fun input : Definition73BottomEndPhaseConfiguration d M ×
        UnionResidual hpath presentations first second d => (input.1,
        reducedResidual schedule hpath presentations first second epsilon input.1 input.2)) '' event) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change StandardBorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : StandardBorelSpace (UnionResidual hpath presentations first second d) := by
    change StandardBorelSpace
      ((ComplementVectorCoordinate hpath presentations first second → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  apply measurableSet_joint_image_of_injOn
    (reducedResidual schedule hpath presentations first second epsilon)
    (measurable_reducedResidual_joint schedule hpath presentations first second epsilon) measurableEvent
  rintro ⟨bottom, left⟩ hleft ⟨otherBottom, right⟩ hright equal
  have sameBottom : bottom = otherBottom := congrArg Prod.fst equal
  subst otherBottom
  have sameCoordinate := (injOn_reducedResidual
    schedule hpath presentations first second epsilon bottom)
      (strict (bottom, left) hleft) (strict (bottom, right) hright) (congrArg Prod.snd equal)
  exact Prod.ext rfl sameCoordinate

/-- Genuine native-volume transport of the whole radial density on every
jointly measurable strict event. Every fixed-bottom section law and the
exact joint image's measurability are derived from the actual original maps. -/
theorem map_joint_reducedResidual_radialJacobian_event
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)
    (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d M ×
      UnionResidual hpath presentations first second d))
    (measurableEvent : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum schedule hpath presentations first second input.1) :
    Measure.map (fun input : Definition73BottomEndPhaseConfiguration d M ×
        UnionResidual hpath presentations first second d => (input.1,
        reducedResidual schedule hpath presentations first second epsilon input.1 input.2))
      ((((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
          (volume : Measure (UnionResidual hpath presentations first second d))).restrict event).withDensity
        (fun input => definition73FixedBottomRadialJacobianProduct hpath presentations input.1
          (decodedOutputs schedule hpath presentations first second input.1 input.2))) =
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (volume : Measure (UnionResidual hpath presentations first second d))).restrict
          ((fun input : Definition73BottomEndPhaseConfiguration d M ×
            UnionResidual hpath presentations first second d => (input.1,
            reducedResidual schedule hpath presentations first second epsilon input.1 input.2)) '' event) := by
  let B := Definition73BottomEndPhaseConfiguration d M
  let U := UnionResidual hpath presentations first second d
  let phi : B → U → U := reducedResidual schedule hpath presentations first second epsilon
  let J : B × U → ℝ≥0∞ := fun input =>
    definition73FixedBottomRadialJacobianProduct hpath presentations input.1
      (decodedOutputs schedule hpath presentations first second input.1 input.2)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure U) := by
    change SigmaFinite
      ((Measure.pi fun _ : ComplementVectorCoordinate hpath presentations first second =>
        (volume : Measure (PhasePoint d))).prod
          (Measure.pi fun _ : M.Atom => (volume : Measure ℝ)))
    infer_instance
  have measurablePhi : Measurable (fun input : B × U => phi input.1 input.2) :=
    measurable_reducedResidual_joint schedule hpath presentations first second epsilon
  have measurableHistory : Measurable (fun input : B × U =>
      (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations first second)
  have measurableJ : Measurable J :=
    (measurable_definition73FixedBottomRadialJacobianProduct hpath presentations).comp
      (g := fun history : B × (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomRadialJacobianProduct hpath presentations history.1 history.2)
      (f := fun input : B × U =>
        (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2))
      measurableHistory
  have measurableImage : MeasurableSet
      ((fun input : B × U => (input.1, phi input.1 input.2)) '' event) :=
    measurableSet_reducedResidual_joint_image
      schedule hpath presentations first second epsilon event measurableEvent strict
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
    exact map_reducedResidual_radialJacobian_event schedule hpath presentations first second epsilon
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

end Boltzmann.Molecule.ActualJointUnionResidualTransport
