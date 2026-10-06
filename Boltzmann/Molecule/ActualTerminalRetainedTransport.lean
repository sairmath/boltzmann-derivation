module

public import Boltzmann.Molecule.ActualTerminalRetainedCoordinates

/-!
# Scalar-one retained-coordinate transport for the actual whole tree source

The independently defined original split-class chain source is expanded
from one native root per original class. Its literal bottom/TOP reader,
jointly with ALL original fixed phases and unchanged signed clocks, has
native complementary volume. No fixed-bottom conditional law, support-based
measure identification or actual terminal native-kernel claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalRetainedTransport

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalAtomPartition ActualTerminalClassFamily
open ActualTerminalClassStarSource ActualTerminalRetainedCoordinates
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)

private instance phaseSigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedSigmaFinite :
    SigmaFinite (volume : Measure (UntouchedStar tree → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance classSigmaFinite :
    SigmaFinite (volume : Measure (OriginalSplitClass tree → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixedSigmaFinite :
    SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private def rootPhaseSplit : (RootCoordinate tree → PhasePoint d) ≃ᵐ
    (RootBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : RootCoordinate tree => PhasePoint d)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : UntouchedStar tree ⊕ OriginalSplitClass tree => PhasePoint d))
      (MeasurableEquiv.refl _))

private def rootPhaseEquiv :
    (RootBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) ≃ᵐ
      (RetainedVectorEdge tree presentations → PhasePoint d) :=
  (rootPhaseSplit tree d).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : RetainedVectorEdge tree presentations => PhasePoint d)
      (rootCoordinateEquiv tree presentations))

private theorem rootPhaseEquiv_apply_basis
    (input : RootBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence)
    (coordinate : RootCoordinate tree) :
    rootPhaseEquiv tree presentations d input (rootCoordinateEquiv tree presentations coordinate) =
      match coordinate with
      | .inl (.inl untouched) => input.1.1 untouched
      | .inl (.inr edgeClass) => input.1.2 edgeClass
      | .inr fixed => input.2 fixed := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : RetainedVectorEdge tree presentations => PhasePoint d)
    (rootCoordinateEquiv tree presentations) ((rootPhaseSplit tree d).symm input)
    (rootCoordinateEquiv tree presentations coordinate) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

private theorem measurePreserving_rootPhaseEquiv :
    MeasurePreserving (rootPhaseEquiv tree presentations d)
      ((rootBlockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (volume : Measure (RetainedVectorEdge tree presentations → PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure
      ((UntouchedStar tree ⊕ OriginalSplitClass tree) → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have outer := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : RootCoordinate tree => PhasePoint d)
  have inner := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : UntouchedStar tree ⊕ OriginalSplitClass tree => PhasePoint d)).prod
      (MeasurePreserving.id
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
  have split : MeasurePreserving (rootPhaseSplit tree d)
      (volume : Measure (RootCoordinate tree → PhasePoint d))
      ((rootBlockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))) :=
    inner.comp outer
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : RetainedVectorEdge tree presentations => PhasePoint d)
    (rootCoordinateEquiv tree presentations)).comp (MeasurePreserving.symm _ split)

/-- Restriction of the SAME original all-edge reader, with ALL original fixed labels. -/
def originalRetainedReader
    (input : PhaseBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) :
    RetainedVectorEdge tree presentations → PhasePoint d :=
  fun edge => allEdgeReader tree d input.2 input.1 edge.val

theorem measurable_originalRetainedReader :
    Measurable (originalRetainedReader tree presentations d) := by
  have whole : Measurable (fun input : PhaseBlocks tree d ×
      Definition73FixedPhaseConfiguration d data.incidence =>
        allEdgeReader tree d input.2 input.1) :=
    (definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
      (((starPhaseEquiv tree d).measurable.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pi_iff.mpr fun edge => (measurable_pi_apply edge.val).comp whole

private theorem originalRetainedReader_roots
    (input : RootBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) :
    originalRetainedReader tree presentations d (rootBlockReader tree d input.1, input.2) =
      rootPhaseEquiv tree presentations d input := by
  funext edge
  obtain ⟨coordinate, rfl⟩ := (rootCoordinateEquiv tree presentations).surjective edge
  rw [rootPhaseEquiv_apply_basis]
  rcases coordinate with (untouched | edgeClass) | fixed
  · change allEdgeReader tree d input.2 (rootBlockReader tree d input.1)
      (rootCoordinateEquiv tree presentations (.inl (.inl untouched))).val = _
    simpa only [rootCoordinateEquiv_untouched, rootBlockReader] using
      allEdgeReader_untouched tree d input.2 (rootBlockReader tree d input.1) untouched
  · change allEdgeReader tree d input.2 (rootBlockReader tree d input.1)
      (rootCoordinateEquiv tree presentations (.inl (.inr edgeClass))).val = _
    simpa only [rootCoordinateEquiv_class, rootBlockReader, rootPhases] using
      allEdgeReader_bond tree d input.2 (rootBlockReader tree d input.1) edgeClass
        (lastBond tree edgeClass)
  · change allEdgeReader tree d input.2 (rootBlockReader tree d input.1)
      (rootCoordinateEquiv tree presentations (.inr fixed)).val = _
    rw [rootCoordinateEquiv_fixed, allEdgeReader_fixed]

/-- Native retained volume is obtained from the independent chain source, not support. -/
theorem measurePreserving_originalRetainedReader :
    MeasurePreserving (originalRetainedReader tree presentations d)
      ((blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (volume : Measure (RetainedVectorEdge tree presentations → PhasePoint d)) := by
  letI : SigmaFinite (rootBlockMeasure tree d) := by unfold rootBlockMeasure; infer_instance
  let expand := Prod.map (rootBlockReader tree d)
    (id : Definition73FixedPhaseConfiguration d data.incidence → _)
  have expanded : MeasurePreserving expand
      ((rootBlockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      ((blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))) :=
    (measurePreserving_rootBlockReader tree d).prod (MeasurePreserving.id _)
  have composite : originalRetainedReader tree presentations d ∘ expand =
      rootPhaseEquiv tree presentations d := by
    funext input
    exact originalRetainedReader_roots tree presentations d input
  have preserving : MeasurePreserving
      (originalRetainedReader tree presentations d ∘ expand)
      ((rootBlockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (volume : Measure (RetainedVectorEdge tree presentations → PhasePoint d)) := by
    rw [composite]
    exact measurePreserving_rootPhaseEquiv tree presentations d
  have result := preserving.map_of_comp
    (measurable_originalRetainedReader tree presentations d) expanded.measurable
  rwa [expanded.map_eq] at result

theorem measurePreserving_complementPhaseEquiv :
    MeasurePreserving (complementPhaseEquiv tree presentations d)
      (volume : Measure (RetainedVectorEdge tree presentations → PhasePoint d))
      ((volume : Measure (data.incidence.BottomEnd → PhasePoint d)).prod
        (volume : Measure (ComplementVectorCoordinate tree presentations → PhasePoint d))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : data.incidence.BottomEnd ⊕ ComplementVectorCoordinate tree presentations => PhasePoint d)).comp
      (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft
        (fun _ : RetainedVectorEdge tree presentations => PhasePoint d)
        (retainedVectorEdgeEquiv tree presentations)))

/-- Literal original bottom and unconsumed TOP coordinates, no new target measure. -/
def originalCoordinates
    (input : PhaseBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) :
    (data.incidence.BottomEnd → PhasePoint d) ×
      (ComplementVectorCoordinate tree presentations → PhasePoint d) :=
  (fun bottom => allEdgeReader tree d input.2 input.1 bottom.val,
    fun coordinate => allEdgeReader tree d input.2 input.1 (branchTopEdge presentations coordinate.val))

theorem originalCoordinates_eq_comp : originalCoordinates tree presentations d =
    complementPhaseEquiv tree presentations d ∘ originalRetainedReader tree presentations d := rfl

theorem measurePreserving_originalCoordinates :
    MeasurePreserving (originalCoordinates tree presentations d)
      ((blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      ((volume : Measure (data.incidence.BottomEnd → PhasePoint d)).prod
        (volume : Measure (ComplementVectorCoordinate tree presentations → PhasePoint d))) := by
  rw [originalCoordinates_eq_comp]
  exact (measurePreserving_complementPhaseEquiv tree presentations d).comp
    (measurePreserving_originalRetainedReader tree presentations d)

/-- Retain every original signed atom clock; no independently fixed-bottom law. -/
def originalHybridCoordinates
    (input : (PhaseBlocks tree d × Definition73FixedPhaseConfiguration d data.incidence) ×
      (data.incidence.Atom → ℝ)) :
    Definition73BottomEndPhaseConfiguration d data.incidence ×
      ((ComplementVectorCoordinate tree presentations → PhasePoint d) ×
        (data.incidence.Atom → ℝ)) :=
  let coordinates := originalCoordinates tree presentations d input.1
  (coordinates.1, (coordinates.2, input.2))

theorem measurePreserving_originalHybridCoordinates :
    MeasurePreserving (originalHybridCoordinates tree presentations d)
      (((blockMeasure tree d).prod
        (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))).prod
          (volume : Measure (data.incidence.Atom → ℝ)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).prod
        (volume : Measure ((ComplementVectorCoordinate tree presentations → PhasePoint d) ×
          (data.incidence.Atom → ℝ)))) := by
  letI : SigmaFinite (familyMeasure tree d) := by unfold familyMeasure; infer_instance
  letI : SigmaFinite (blockMeasure tree d) := by unfold blockMeasure; infer_instance
  letI : SigmaFinite (volume : Measure (data.incidence.BottomEnd → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (ComplementVectorCoordinate tree presentations → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (data.incidence.Atom → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have vectorClock := (measurePreserving_originalCoordinates tree presentations d).prod
    (MeasurePreserving.id (volume : Measure (data.incidence.Atom → ℝ)))
  have law := (measurePreserving_prodAssoc
    (volume : Measure (data.incidence.BottomEnd → PhasePoint d))
    (volume : Measure (ComplementVectorCoordinate tree presentations → PhasePoint d))
    (volume : Measure (data.incidence.Atom → ℝ))).comp vectorClock
  change MeasurePreserving (originalHybridCoordinates tree presentations d) _ _ at law
  exact law

end

end Boltzmann.Molecule.ActualTerminalRetainedTransport
