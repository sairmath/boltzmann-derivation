module

public import Boltzmann.Estimates.Prop1217ActualNoneForestSource
public import Boltzmann.Estimates.Prop1217NoneInnerPrefix

/-!
# Original none selection produces the actual Option 1 inner prefix

Use the same original selector and literal original-Y pullback on the
actual free band. Construct its outside-UP and upper-only sweep in one
chronological run. Transfer the outside cost back to the original source
component count. All final forest, guard, Y and terminality properties
come from this execution, without selecting a replacement output Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original none source constructs its actual inner prefix and pays
its entire Four cost by the original unselected strict-lower components. -/
theorem q1217_actual_none_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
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
    let M := free.incidence
    ∃ (cuts : List M.Atom) (T : Finset M.Atom) (outside sweep P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (view.atomsAtThin sel.zetaU) S cuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S ∧
      sweep.start = S ∧ sweep.remaining = T ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ P.steps = outside.steps ++ sweep.steps ∧
      P.fourCount = outside.fourCount ∧
      P.fourCount ≤ data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ nativeY ∪ view.atomsAtThin sel.zetaU ∧
      M.IsForestIn (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation T ∧
      M.NoCTopFixedEndIn T T ∧ nativeY ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ nativeY) ∧
      (∀ a ∈ nativeY, M.degreeIn T a = 4) ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      ∀ a ∈ view.atomsThinIio sel.zetaU, ∀ e : M.Edge,
        M.SegmentIntact S e → a ∈ M.segmentAtoms e → M.SegmentIntact T e := by
  intro Y A free atoms view nativeY S M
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
  obtain ⟨_full, carrier, entryForest, _entryTop, _entryKeep, _entryFree, _entryFour⟩ :=
    q1217_actual_none_forest_source data wf full R empty ordered sel forestUpper
  have nativeForest : M.IsForestIn wfFree.linePathWellFormed.bondOrientation
      (nativeY ∪ view.atomsAtThin sel.zetaU) := carrier ▸ entryForest
  have allBelow (a : M.Atom) : (view.thinLayer a).Le sel.zetaU := by
    have member : a ∈ view.atomsThinIcc lower sel.zetaU := whole.symm ▸ Finset.mem_univ a
    exact ((view.mem_atomsThinIcc lower sel.zetaU a).mp member).2.2
  have outsideInside : R.atomsThinIio sel.zetaU \ Y ⊆ A := by
    intro a member
    have below := (R.mem_atomsThinIio sel.zetaU a).mp (Finset.mem_sdiff.mp member).1
    exact (R.mem_atomsThinIcc lower sel.zetaU a).mpr
      ⟨below.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt below.2⟩
  have outsideEq : view.atomsThinIio sel.zetaU \ nativeY =
      Finset.univ.filter (fun a : M.Atom => (atoms a).val ∈ R.atomsThinIio sel.zetaU \ Y) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (middle a) (not_congr (y a))
  have outsideCount : M.bondComponentNumber (view.atomsThinIio sel.zetaU \ nativeY) ≤
      data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) := by
    rw [outsideEq]
    exact q1215_actual_free_region_component_count_le data wf A
      (R.atomsThinIio sel.zetaU \ Y) outsideInside
  obtain ⟨cuts, T, outside, sweep, P, trace, outsideStart, outsideEnd, sweepStart, sweepEnd,
    sweepSteps, two, start, remaining, steps, cost, budget, shapes, region, forest,
    noTop, keep, freeY, four, terminal, segments⟩ :=
    q1217_none_component_inner_prefix free wfFree (generalCutOutputData_isRegular data wf A regular true)
      (p1218_actual_output_noTwoOvSegments data wf noTwo A true) nativeFull view nativeEmpty nativeOrder
      sel.zetaU allBelow nativeY nativeInside nativeClosed nativeForest
  exact ⟨cuts, T, outside, sweep, P, trace, outsideStart, outsideEnd, sweepStart, sweepEnd,
    sweepSteps, two, start, remaining, steps, cost, budget.trans outsideCount, shapes, region,
    forest, noTop, keep, freeY, four, terminal, segments⟩

end Boltzmann.HardSphere
