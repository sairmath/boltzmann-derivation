module

public import Boltzmann.HardSphere.Definition514AssociatedRawBottomFiberProduct
public import Boltzmann.HardSphere.Definition514AssociatedBottomVolume
public import Boltzmann.HardSphere.Definition514ComponentIntegralFactorization

/-!
# The actual singular regular joint measure over all component parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and the complete-component
decomposition in Proposition 5.16, together with Definition 7.3 and the
bottom-conditioned construction in Proposition 7.5, pages 49--53 and 64--67.

Integrating the proved ACTUAL fixed-bottom fiber product against the
proved volume-preserving ALL-bottom chart identifies the original singular
regular joint measure with the product of the independently scheduled
component measures. Equality is checked on measurable rectangles using
finite dependent-product Tonelli. Sigma-finiteness of the actual joint
measures and finiteness of the actual bottom fibers are DERIVED.

No all-state Lebesgue measure replaces a singular conditional measure.
Independent schedules and genuine presentation families, every C/O atom,
every bottom/empty end, arbitrary real diameter and empty parts are retained.
This is the unwindowed regular joint measure, not a general fixed-end
associated integral, a full Delta identification, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

attribute [local instance 100] Fintype.ofFinite

/-- The exact all-state chart transports the ACTUAL regular joint measure
to the product of the ACTUAL regular joint measures on all original parts. -/
theorem definition514ScheduledRegularJointMeasure_map_eq_components (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure
      (d := d) sourcePresentations epsilon).map
        (definition514AssociatedStateMeasurableEquiv M Hprev d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        (componentSchedules part).definition73ScheduledRegularJointMeasure
          (d := d) (componentPresentations part) epsilon) := by
  letI : Fintype M.1.data.incidence.BottomEnd := Fintype.ofFinite _
  letI : ∀ part : Option (Definition514SingleRoot M Hprev),
      Fintype (definition514ComponentPart M Hprev part).data.incidence.BottomEnd :=
    fun _ => Fintype.ofFinite _
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let bottomChart := definition514AssociatedBottomMeasurableEquiv M Hprev d
  let localKernel (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73RawBottomBoundaryKernel
      (d := d) (componentPresentations part) epsilon
  let localJoint (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73ScheduledRegularJointMeasure
      (d := d) (componentPresentations part) epsilon
  letI : ∀ part, SigmaFinite (localJoint part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73ScheduledRegularJointMeasure
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  letI : ∀ part : Option (Definition514SingleRoot M Hprev),
      SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d
        (definition514ComponentPart M Hprev part).data.incidence)) := by
    intro part
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  change (sourceSchedule.definition73ScheduledRegularJointMeasure
    sourcePresentations epsilon).map stateChart = Measure.pi localJoint
  symm
  apply Measure.pi_eq
  intro sets measurableSets
  let rectangle := Set.pi Set.univ sets
  have measurableRectangle : MeasurableSet rectangle :=
    MeasurableSet.univ_pi measurableSets
  have fiberRectangle (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence) :
      sourceSchedule.definition73RawBottomBoundaryKernel sourcePresentations epsilon bottom
          (stateChart ⁻¹' rectangle) =
        ∏ part : Option (Definition514SingleRoot M Hprev),
          localKernel part (bottomChart bottom part) (sets part) := by
    letI : ∀ part, IsFiniteMeasure (localKernel part (bottomChart bottom part)) := fun part =>
      (componentSchedules part).isFiniteMeasure_definition73RawBottomBoundaryKernel
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon (bottomChart bottom part)
    have fibers := congrArg (fun measure => measure rectangle)
      (definition514RawBottomBoundaryKernel_map_eq_components M Hprev
        sourceSchedule componentSchedules sourcePresentations componentPresentations
        epsilon bottom)
    rw [Measure.map_apply stateChart.measurable measurableRectangle] at fibers
    have sameEnumeration : Fintype.ofFinite (Option (Definition514SingleRoot M Hprev)) =
        (inferInstance : Fintype (Option (Definition514SingleRoot M Hprev))) :=
      Subsingleton.elim _ _
    rw [sameEnumeration] at fibers
    exact fibers.trans (Measure.pi_pi _ sets)
  rw [Measure.map_apply stateChart.measurable measurableRectangle]
  rw [RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure]
  rw [Measure.bind_apply (measurableRectangle.preimage stateChart.measurable)
    (Kernel.aemeasurable _)]
  calc
    _ = ∫⁻ bottom, ∏ part : Option (Definition514SingleRoot M Hprev),
        localKernel part (bottomChart bottom part) (sets part) := by
      apply lintegral_congr
      exact fiberRectangle
    _ = ∫⁻ bottoms : (∀ part : Option (Definition514SingleRoot M Hprev),
        Definition73BottomEndPhaseConfiguration d
          (definition514ComponentPart M Hprev part).data.incidence),
        ∏ part : Option (Definition514SingleRoot M Hprev),
        localKernel part (bottoms part) (sets part) :=
      by
        have coordinates := lintegral_comp_definition514AssociatedBottomMeasurableEquiv
          M Hprev d (fun bottoms => ∏ part, localKernel part (bottoms part) (sets part))
        have sameRootEnumeration : Fintype.ofFinite (Definition514SingleRoot M Hprev) =
            (inferInstance : Fintype (Definition514SingleRoot M Hprev)) :=
          Subsingleton.elim _ _
        rw [sameRootEnumeration] at coordinates
        exact coordinates
    _ = ∏ part : Option (Definition514SingleRoot M Hprev),
        ∫⁻ bottom, localKernel part bottom (sets part) := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.lintegral_fintype_prod_eq_prod
        (fun part => ((localKernel part).measurable_coe (measurableSets part)).aemeasurable)
    _ = ∏ part : Option (Definition514SingleRoot M Hprev), localJoint part (sets part) := by
      apply Finset.prod_congr rfl
      intro part _
      exact (Measure.bind_apply (measurableSets part)
        (Kernel.aemeasurable (localKernel part))).symm

end

end Boltzmann.HardSphere
