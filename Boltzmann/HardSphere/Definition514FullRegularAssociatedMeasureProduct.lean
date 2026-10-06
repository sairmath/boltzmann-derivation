module

public import Boltzmann.HardSphere.Definition514FullAssociatedCoordinates
public import Boltzmann.HardSphere.Definition514AssociatedRegularJointProduct
public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure

/-!
# Actual full-real associated measure over all original component parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and the complete-component
decomposition in Proposition 5.16, with Definition 7.3 and the explicitly
full-molecule setting of Proposition 7.5, printed pp. 49--53 and 64--67.

For an explicitly full ORIGINAL molecule, the exact full-real component
chart transports the actual full regular associated measure to the product
of the actual full regular associated measures on all component parts.
Each component's fullness is DERIVED from the original primitive edge-form
reader. Independent schedules and genuine presentation families are retained.

The proof sends both measures through the product of their genuine
full-real/all-edge charts, uses the proved actual regular joint product,
and applies injectivity of that measurable equivalence's measure map.
Product mapping uses DERIVED target joint sigma-finiteness. No ambient
all-state Lebesgue measure is substituted under a singular measure.

All real diameters, dimensions, complete real atom clocks, empty ends and
empty parts remain. This is the regular-only unwindowed measure: no epsilon
factor, time-domain restriction, physical-indicator equality, general
fixed-end construction or Proposition-7.5 identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hfull : M.1.data.IsFull) {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

-- The existing finite part carrier is only enumerated, not replaced.
attribute [local instance 100] Fintype.ofFinite

/-- The actual full-real associated measure factors under the exact full
component chart. Only ORIGINAL fullness is supplied; all component
fullness and the joint sigma-finiteness used in product mapping are proved. -/
theorem definition514FullRegularAssociatedMeasure_map_eq_components (epsilon : ℝ) :
    (sourceSchedule.definition73FullRegularAssociatedMeasure
      (d := d) hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon).map
        (definition514FullAssociatedMeasurableEquiv M Hprev hfull d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        (componentSchedules part).definition73FullRegularAssociatedMeasure
          (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon) := by
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let fullChart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  let componentChart (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
      (definition514ComponentPart_isFull M Hprev hfull part)
  let productChart := MeasurableEquiv.piCongrRight componentChart
  let sourceMeasure := sourceSchedule.definition73FullRegularAssociatedMeasure
    (d := d) hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
  let localFull (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73FullRegularAssociatedMeasure
      (d := d) (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  let localJoint (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73ScheduledRegularJointMeasure
      (d := d) (componentPresentations part) epsilon
  letI : ∀ part, SigmaFinite (localJoint part) := fun part =>
    (componentSchedules part).sigmaFinite_definition73ScheduledRegularJointMeasure
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon
  have localPreserving (part : Option (Definition514SingleRoot M Hprev)) :
      MeasurePreserving (componentChart part) (localFull part) (localJoint part) :=
    ⟨(componentChart part).measurable,
      (componentSchedules part).definition73FullRegularAssociatedMeasure_map_allEdge
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon⟩
  have productMap : (Measure.pi localFull).map productChart = Measure.pi localJoint :=
    (MeasureTheory.measurePreserving_pi localFull localJoint localPreserving).map_eq
  have square : productChart ∘ fullChart = stateChart ∘ sourceChart := by
    funext input part
    exact definition514FullAssociatedMeasurableEquiv_allEdge M Hprev hfull d input part
  have sourceMap : sourceMeasure.map sourceChart =
      sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon :=
    sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
  have jointProduct :
      (sourceSchedule.definition73ScheduledRegularJointMeasure
        sourcePresentations epsilon).map stateChart = Measure.pi localJoint := by
    classical
    have product := definition514ScheduledRegularJointMeasure_map_eq_components M Hprev
      sourceSchedule componentSchedules sourcePresentations componentPresentations
      (d := d) epsilon
    have sameRootEnumeration :
        (Subtype.fintype fun root => M.1.data.layers.IsRootLine root ∧
          definition57ExactComponentOfLine M.1 root ∉
            definition514CanonicalResidualComponents M.1 Hprev) =
        Fintype.ofFinite (Definition514SingleRoot M Hprev) := Subsingleton.elim _ _
    rw [sameRootEnumeration] at product
    exact product
  change sourceMeasure.map fullChart = Measure.pi localFull
  apply productChart.measurableEmbedding.map_injective
  calc
    (sourceMeasure.map fullChart).map productChart =
        (sourceMeasure.map sourceChart).map stateChart := by
      rw [Measure.map_map productChart.measurable fullChart.measurable,
        Measure.map_map stateChart.measurable sourceChart.measurable]
      exact congrArg (fun mapping => sourceMeasure.map mapping) square
    _ = (sourceSchedule.definition73ScheduledRegularJointMeasure
        sourcePresentations epsilon).map stateChart :=
      congrArg (fun measure => measure.map stateChart) sourceMap
    _ = Measure.pi localJoint := jointProduct
    _ = (Measure.pi localFull).map productChart := productMap.symm

end

end Boltzmann.HardSphere
