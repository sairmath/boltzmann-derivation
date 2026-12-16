module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexForest
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeAttachments

/-!
# Original thin source supplies the actual band's forest and attachment data

On the same actual free closed band, transfer all three original region
forests, original Y unique attachment and original Y component attachments
through literal atom/bond readers. Bound the native upper thin-layer
component count by the original N upper component count. These are source
inputs for canonicality and the full-upper budget of the actual trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Original source region forests and Y attachments supply every native
forest/attachment premise and the original upper component charge. -/
theorem q1215_actual_band_source_forests
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y))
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
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty geometry.parentThin lower upper
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt geometry.zeta_lt)
  have upperInside : R.atomsAtThin upper ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt geometry.zeta_lt) (ThinLayer.le_refl _)
  have yInside : Y ⊆ A := by
    intro a member
    have middle := (R.mem_atomsThinIoo lower upper a).mp (geometry.ycomp_subset member)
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
    exact (opt1_ycomp_not_mem_thin source geometry inY).1 inUpper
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

end Boltzmann.Molecule.RawIncidence
