module

public import Boltzmann.Estimates.Prop1217NoneForestEntry
public import Boltzmann.Estimates.Prop1215ActualFreeYComponents
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexForest

/-!
# The original none-selection generates its actual retained forest source

The closed band from the lowest thin layer is exactly the interval with
no lower bound, including any atoms at that lowest layer. Construct its
actual free output and carry the original none-Y by the literal atom map.
Original selected-component closure, upper forest and unique attachment
then derive the retained forest and no-top condition on this same output.
There is no output Y reselection or absent-layer emptiness assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The genuine none-band includes the lowest fiber rather than discarding it. -/
theorem q1217_none_closed_band
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (upper : ThinLayer layers.bounds) :
    R.atomsThinIcc (layerSelectionLowestThin layers.bounds) upper =
      layerSelectionAtomsThinIic R upper := by
  ext a
  simp only [R.mem_atomsThinIcc, layerSelectionAtomsThinIic, Finset.mem_filter,
    R.mem_survivors, layerSelectionLowestThin_le, true_and]

/-- Original none-Y and original upper forest construct the actual free
band's retained forest/no-top entry, with exact literal Y and atom carriers. -/
theorem q1217_actual_none_forest_source
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) sel.zetaU
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let view := q1215_actual_output_thin_refinement data wf A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let S := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    free.IsFull ∧ S = nativeY ∪ view.atomsAtThin sel.zetaU ∧
      free.incidence.IsForestIn
        (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation S ∧
      free.incidence.NoCTopFixedEndIn S S ∧ nativeY ⊆ S ∧
      free.incidence.yfeNoFixedEndIn S (S ∩ nativeY) ∧
      ∀ a ∈ nativeY, free.incidence.degreeIn S a = 4 := by
  intro Y A free atoms view nativeY S
  let wfFree := generalCutOutputData_wellFormed data wf A true
  let lower := layerSelectionLowestThin data.layers.bounds
  obtain ⟨nativeFull, nativeEmpty, nativeOrder, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower sel.zetaU
  have y (a : free.incidence.Atom) : a ∈ nativeY ↔ (atoms a).val ∈ Y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have middle (a : free.incidence.Atom) : a ∈ view.atomsThinIio sel.zetaU ↔
      (atoms a).val ∈ R.atomsThinIio sel.zetaU := by
    simp only [LayerData.Refinement.mem_atomsThinIio]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      (R.thinLayer (atoms a).val).Lt sel.zetaU) ↔
      ((atoms a).val ∉ R.deleted ∧ (R.thinLayer (atoms a).val).Lt sel.zetaU)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have sourceInside : Y ⊆ R.atomsThinIio sel.zetaU :=
    proposition1213Y_subset R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
  have sourceClosed := q1213_actual_Y_component_closed R wf.linePathWellFormed.bondOrientation
    (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower sel.zetaU
  have nativeInside : nativeY ⊆ view.atomsThinIio sel.zetaU :=
    fun a member => (middle a).mpr (sourceInside ((y a).mp member))
  have nativeClosed : ∀ a ∈ nativeY, ∀ b ∈ view.atomsThinIio sel.zetaU,
      free.incidence.BondAdjacent a b → b ∈ nativeY := by
    intro a inY b inMiddle adjacent
    apply (y b).mpr
    apply sourceClosed (atoms a).val ((y a).mp inY) (atoms b).val ((middle b).mp inMiddle)
    rcases adjacent with parent | child
    · exact Or.inl ((q1215_actual_free_convex_parent_iff data wf A convex a b).mp parent)
    · exact Or.inr ((q1215_actual_free_convex_parent_iff data wf A convex b a).mp child)
  have sourceRegion : Y ∪ R.atomsAtThin sel.zetaU ⊆ A := by
    intro a member
    rcases Finset.mem_union.mp member with inY | inUpper
    · have below := (R.mem_atomsThinIio sel.zetaU a).mp (sourceInside inY)
      exact (R.mem_atomsThinIcc lower sel.zetaU a).mpr
        ⟨below.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt below.2⟩
    · exact R.atomsAtThin_subset_atomsThinIcc (layerSelectionLowestThin_le _ _) (ThinLayer.le_refl _) inUpper
  have region : nativeY ∪ view.atomsAtThin sel.zetaU =
      Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y ∪ R.atomsAtThin sel.zetaU) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr (y a) (q1215_actual_output_thin_fiber data wf A true R empty sel.zetaU a)
  have nativeForest : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation
      (nativeY ∪ view.atomsAtThin sel.zetaU) := by
    rw [region]
    exact q1215_actual_free_convex_region_forest data wf wf.linePathWellFormed.bondOrientation A
      (Y ∪ R.atomsAtThin sel.zetaU) sourceRegion convex
      (q1217_none_original_upper_forest wf.linePathWellFormed R wf.linePathWellFormed.bondOrientation
        wf.atomsWithinLifespans ordered sel forestUpper)
  have allBelow (a : free.incidence.Atom) : (view.thinLayer a).Le sel.zetaU := by
    have member : a ∈ view.atomsThinIcc lower sel.zetaU := whole.symm ▸ Finset.mem_univ a
    exact ((view.mem_atomsThinIcc lower sel.zetaU a).mp member).2.2
  exact ⟨nativeFull, q1217_none_component_forest_entry wfFree.linePathWellFormed nativeFull
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts view nativeEmpty nativeOrder
    sel.zetaU allBelow nativeY nativeInside nativeClosed wfFree.linePathWellFormed.bondOrientation nativeForest⟩

end Boltzmann.HardSphere
