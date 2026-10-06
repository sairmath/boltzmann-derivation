module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeGCount

/-!
# The actual closed thin band's G is exactly original thin N's G

Use the canonical actual band setup's literal lower, upper, Y and middle
readers. Actual thin order and original Y containment derive both target containments
and convexity of the selected closed band. The exact component/boundary
bijection then identifies Definition 12.14 G itself, with no native count
assumption, Opt1Geometry premise or change of original regions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Definition 12.14 G on the same actual free thin band equals G on the
original thin-N lower and target regions, via literal component/bond readers. -/
theorem q1215_actual_ordered_band_G_count
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    free.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp =
      data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y := by
  intro A free C
  let atoms := generalCutOutputAtomEquiv data wf A true
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered)
  have upperInside : R.atomsAtThin upper ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt zetaOrdered) (ThinLayer.le_refl _)
  have middleInside : R.atomsThinIoo lower upper ⊆ A := by
    intro a member
    have middle := (R.mem_atomsThinIoo lower upper a).mp member
    exact (R.mem_atomsThinIcc lower upper a).mpr
      ⟨middle.1, ThinLayer.le_of_lt middle.2.1, ThinLayer.le_of_lt middle.2.2⟩
  have wInside : R.atomsAtThin upper ∪ Y ⊆ A :=
    Finset.union_subset upperInside (yMiddle.trans middleInside)
  have zInside : R.atomsAtThin upper ∪ R.atomsThinIoo lower upper ⊆ A :=
    Finset.union_subset upperInside middleInside
  have yReader (a : free.incidence.Atom) : a ∈ C.Ycomp ↔ (atoms a).val ∈ Y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have middleReader (a : free.incidence.Atom) :
      a ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU ↔
        (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      lower.Lt (R.thinLayer (atoms a).val) ∧ (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have lowerEq : C.refinement.atomsAtThin C.zetaD =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty lower a
  have wEq : C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ Y) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr (q1215_actual_output_thin_fiber data wf A true R empty upper a)
      (yReader a)
  have zEq : C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr (q1215_actual_output_thin_fiber data wf A true R empty upper a) (middleReader a)
  unfold definition1214LayerG
  rw [lowerEq, wEq, zEq]
  exact q1215_actual_free_convex_G_count data wf wf.linePathWellFormed.bondOrientation A
    (R.atomsAtThin lower) (R.atomsAtThin upper ∪ Y) (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)
    lowerInside wInside zInside convex

end Boltzmann.HardSphere
