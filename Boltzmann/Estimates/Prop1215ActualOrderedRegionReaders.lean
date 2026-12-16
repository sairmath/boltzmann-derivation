module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup

/-!
# Literal original regions on the actual ordered free band

Actual thin order, strict boundary order and original Y middle containment
suffice for all literal atom readers. In particular actual Definition 12.14
V is exactly the preimage of original V, using the genuine convex component
and attachment equivalence. Keep the original up/down zones, outside,
isolated, Y and middle identities without an Opt1Geometry assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- All seven actual region readers retain their original source meaning,
including the unchanged Definition 12.14 V, using actual thin order. -/
theorem q1215_actual_ordered_band_region_readers
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let native := q1215_actual_free_band_setup data wf R lower upper Y
    (∀ a : free.incidence.Atom, a ∈ native.upZone ↔ (atoms a).val ∈ source.upZone) ∧
    (∀ a : free.incidence.Atom, a ∈ native.downZone ↔ (atoms a).val ∈ source.downZone) ∧
    (∀ a : free.incidence.Atom, a ∈ native.outside ↔ (atoms a).val ∈ source.outside) ∧
    (∀ a : free.incidence.Atom, a ∈ native.isolated ↔ (atoms a).val ∈ source.isolated) ∧
    (∀ a : free.incidence.Atom, a ∈ native.Ycomp ↔ (atoms a).val ∈ Y) ∧
    (∀ a : free.incidence.Atom, a ∈ native.refinement.atomsThinIoo lower upper ↔
      (atoms a).val ∈ R.atomsThinIoo lower upper) ∧
    (∀ a : free.incidence.Atom, a ∈ native.bandV ↔ (atoms a).val ∈ source.bandV) := by
  intro source A free atoms native
  have y (a : free.incidence.Atom) : a ∈ native.Ycomp ↔ (atoms a).val ∈ Y := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have fiber (z : ThinLayer data.layers.bounds) (a : free.incidence.Atom) :
      a ∈ native.refinement.atomsAtThin z ↔ (atoms a).val ∈ R.atomsAtThin z :=
    q1215_actual_output_thin_fiber data wf A true R empty z a
  have middle (a : free.incidence.Atom) : a ∈ native.refinement.atomsThinIoo lower upper ↔
      (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      lower.Lt (R.thinLayer (atoms a).val) ∧ (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered)
  have targetInside : R.atomsAtThin upper ∪ Y ⊆ A := by
    intro a member
    rcases Finset.mem_union.mp member with upperMember | inY
    · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt zetaOrdered)
        (ThinLayer.le_refl _) upperMember
    · have inMiddle := (R.mem_atomsThinIoo lower upper a).mp (yMiddle inY)
      exact (R.mem_atomsThinIcc lower upper a).mpr
        ⟨inMiddle.1, ThinLayer.le_of_lt inMiddle.2.1, ThinLayer.le_of_lt inMiddle.2.2⟩
  have lowerEq : native.refinement.atomsAtThin lower =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fiber lower a
  have targetEq : native.refinement.atomsAtThin upper ∪ native.Ycomp =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ Y) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fiber upper a, y a]
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have v (a : free.incidence.Atom) : a ∈ native.bandV ↔ (atoms a).val ∈ source.bandV := by
    change a ∈ free.incidence.definition1214V native.hbond
      (native.refinement.atomsAtThin lower) (native.refinement.atomsAtThin upper ∪ native.Ycomp) ↔
      (atoms a).val ∈ data.incidence.definition1214V source.hbond
        (R.atomsAtThin lower) (R.atomsAtThin upper ∪ Y)
    rw [lowerEq, targetEq]
    exact q1215_actual_free_convex_definition1214V_iff data wf source.hbond A
      (R.atomsAtThin lower) (R.atomsAtThin upper ∪ Y) lowerInside targetInside convex a
  refine ⟨?_, ?_, ?_, ?_, y, middle, v⟩
  · intro a
    simp only [Opt1Setup.upZone, Finset.mem_union]
    change (a ∈ native.Ycomp ∨ a ∈ native.refinement.atomsAtThin upper) ↔
      ((atoms a).val ∈ Y ∨ (atoms a).val ∈ R.atomsAtThin upper)
    rw [y a, fiber upper a]
  · intro a
    simp only [Opt1Setup.downZone, Finset.mem_union]
    change (a ∈ native.Ycomp ∨ a ∈ native.bandV) ↔
      ((atoms a).val ∈ Y ∨ (atoms a).val ∈ source.bandV)
    rw [y a, v a]
  · intro a
    simp only [Opt1Setup.outside, Finset.mem_sdiff]
    change (a ∈ native.refinement.atomsThinIoo lower upper ∧ a ∉ native.Ycomp) ↔
      ((atoms a).val ∈ R.atomsThinIoo lower upper ∧ (atoms a).val ∉ Y)
    rw [middle a, y a]
  · intro a
    simp only [Opt1Setup.isolated, Finset.mem_sdiff]
    change (a ∈ native.refinement.atomsAtThin lower ∧ a ∉ native.bandV) ↔
      ((atoms a).val ∈ R.atomsAtThin lower ∧ (atoms a).val ∉ source.bandV)
    rw [fiber lower a, v a]

end Boltzmann.HardSphere
