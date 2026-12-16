module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSourceForests

/-!
# Original forests and attachments on the unchanged actual free band

Transport the original regions, forests and attachments through the existing
free-band setup and literal atom/bond readers. The proof needs only actual
thin order, strict boundary order and original Y containment in the middle;
it uses none of the all-port segment-zone clauses of Opt1Geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Original source region forests and Y attachments supply every native
forest/attachment premise and the original upper component charge. -/
theorem q1215_actual_band_original_forests
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (forestY : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation Y)
    (uniqueY : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation Y (R.atomsAtThin upper))
    (attachedY : ∀ y (hy : y ∈ Y),
      (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfAtomIn Y ⟨y, hy⟩) (R.atomsAtThin upper)).Nonempty) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU) ∧
      M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD) ∧ M.IsForestIn C.hbond C.Ycomp ∧
      M.ForestUnionUniqueAttachment C.hbond C.Ycomp (C.refinement.atomsAtThin C.zetaU) ∧
      (∀ y (hy : y ∈ C.Ycomp), (M.udBondsBetween C.hbond
        (M.componentOfAtomIn C.Ycomp ⟨y, hy⟩) (C.refinement.atomsAtThin C.zetaU)).Nonempty) ∧
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) := by
  intro A free C M
  let atoms := generalCutOutputAtomEquiv data wf A true
  let source := q1215_source_thin_setup data wf R lower upper Y
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered)
  have upperInside : R.atomsAtThin upper ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt zetaOrdered) (ThinLayer.le_refl _)
  have yInside : Y ⊆ A := by
    intro a member
    have middle := (R.mem_atomsThinIoo lower upper a).mp (yMiddle member)
    exact (R.mem_atomsThinIcc lower upper a).mpr
      ⟨middle.1, ThinLayer.le_of_lt middle.2.1, ThinLayer.le_of_lt middle.2.2⟩
  have upperEq : C.refinement.atomsAtThin C.zetaU = Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty upper a
  have lowerEq : C.refinement.atomsAtThin C.zetaD = Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty lower a
  have yEq : C.Ycomp = Finset.univ.filter (fun a => (atoms a).val ∈ Y) := rfl
  have apart : Disjoint Y (R.atomsAtThin upper) := by
    apply Finset.disjoint_left.mpr
    intro a inY inUpper
    have strict := ((R.mem_atomsThinIoo lower upper a).mp (yMiddle inY)).2.2
    have layer := ((R.mem_atomsAtThin upper a).mp inUpper).2
    exact ThinLayer.lt_irrefl _ (layer ▸ strict)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [upperEq]
    exact q1215_actual_free_convex_region_forest data wf wf.linePathWellFormed.bondOrientation
      A (R.atomsAtThin upper) upperInside convex forestUpper
  · rw [lowerEq]
    exact q1215_actual_free_convex_region_forest data wf wf.linePathWellFormed.bondOrientation
      A (R.atomsAtThin lower) lowerInside convex forestLower
  · rw [yEq]
    exact q1215_actual_free_convex_region_forest data wf wf.linePathWellFormed.bondOrientation
      A Y yInside convex forestY
  · rw [yEq, upperEq]
    exact q1215_actual_free_convex_unique_attachment data wf wf.linePathWellFormed.bondOrientation
      A Y (R.atomsAtThin upper) yInside apart convex uniqueY
  · rw [yEq, upperEq]
    exact q1215_actual_free_component_attachments data wf wf.linePathWellFormed.bondOrientation
      A Y (R.atomsAtThin upper) yInside upperInside attachedY
  · rw [upperEq]
    exact q1215_actual_free_region_component_count_le data wf A (R.atomsAtThin upper) upperInside

end Boltzmann.HardSphere
