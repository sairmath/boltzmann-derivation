module

public import Boltzmann.Estimates.Prop1213OriginalHalfYForest
public import Boltzmann.Estimates.Prop1217ActualNoneCompleteLinks
public import Boltzmann.Estimates.Prop1217ActualBottomSegmentSweep

/-!
# The corrected original selector drives the same actual none inner cut

Use its literal original Y and the actual free-band atom map. The proved
original attachment geometry supplies the native forest and no-top entry.
Execute the existing outside-UP and upper-only degree-two algorithm in
one actual run. All initially intact nonempty native bottom segments,
including upper-anchored ones, survive that SAME trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Original none-Y and original upper forest construct the actual free
band's retained forest/no-top entry, with exact literal Y and atom carriers. -/
private theorem half_none_forest_source
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1) (full : source.data.IsFull)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let S := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    free.IsFull ∧ S = nativeY ∪ view.atomsAtThin sel.zetaU ∧
      free.incidence.IsForestIn
        (generalCutOutputData_wellFormed source.data source.wellFormed A true).linePathWellFormed.bondOrientation S ∧
      free.incidence.NoCTopFixedEndIn S S ∧ nativeY ⊆ S ∧
      free.incidence.yfeNoFixedEndIn S (S ∩ nativeY) ∧
      ∀ a ∈ nativeY, free.incidence.degreeIn S a = 4 := by
  intro Y A free atoms view nativeY S
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  let lower := layerSelectionLowestThin source.data.layers.bounds
  obtain ⟨nativeFull, nativeEmpty, nativeOrder, whole⟩ :=
    q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered lower sel.zetaU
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
    proposition1213Y_subset R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
  have sourceClosed := q1213_actual_Y_component_closed R source.wellFormed.linePathWellFormed.bondOrientation
    (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
  have convex := q1215_actual_thin_band_parent_convex source.data.incidence R empty ordered lower sel.zetaU
  have nativeInside : nativeY ⊆ view.atomsThinIio sel.zetaU :=
    fun a member => (middle a).mpr (sourceInside ((y a).mp member))
  have nativeClosed : ∀ a ∈ nativeY, ∀ b ∈ view.atomsThinIio sel.zetaU,
      free.incidence.BondAdjacent a b → b ∈ nativeY := by
    intro a inY b inMiddle adjacent
    apply (y b).mpr
    apply sourceClosed (atoms a).val ((y a).mp inY) (atoms b).val ((middle b).mp inMiddle)
    rcases adjacent with parent | child
    · exact Or.inl ((q1215_actual_free_convex_parent_iff source.data source.wellFormed A convex a b).mp parent)
    · exact Or.inr ((q1215_actual_free_convex_parent_iff source.data source.wellFormed A convex b a).mp child)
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
    exact or_congr (y a) (q1215_actual_output_thin_fiber source.data source.wellFormed A true R empty sel.zetaU a)
  have nativeForest : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation
      (nativeY ∪ view.atomsAtThin sel.zetaU) := by
    rw [region]
    exact q1215_actual_free_convex_region_forest source.data source.wellFormed source.wellFormed.linePathWellFormed.bondOrientation A
      (Y ∪ R.atomsAtThin sel.zetaU) sourceRegion convex
      (q1213_half_Y_upper_forest lowest ordered sel none forestUpper)
  have allBelow (a : free.incidence.Atom) : (view.thinLayer a).Le sel.zetaU := by
    have member : a ∈ view.atomsThinIcc lower sel.zetaU := whole.symm ▸ Finset.mem_univ a
    exact ((view.mem_atomsThinIcc lower sel.zetaU a).mp member).2.2
  exact ⟨nativeFull, q1217_none_component_forest_entry wfFree.linePathWellFormed nativeFull
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts view nativeEmpty nativeOrder
    sel.zetaU allBelow nativeY nativeInside nativeClosed wfFree.linePathWellFormed.bondOrientation nativeForest⟩


/-- The original none source constructs its actual inner prefix and pays
its entire Four cost by the original unselected strict-lower components. -/
theorem q1217_actual_half_none_inner_prefix
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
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
      P.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ nativeY ∪ view.atomsAtThin sel.zetaU ∧
      M.IsForestIn (generalCutOutputData_wellFormed source.data source.wellFormed A true).linePathWellFormed.bondOrientation T ∧
      M.NoCTopFixedEndIn T T ∧ nativeY ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ nativeY) ∧
      (∀ a ∈ nativeY, M.degreeIn T a = 4) ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      ∀ e : M.BottomEnd, M.edgeForm e.val ≠ .emptyEnd →
        M.SegmentIntact S e.val → M.SegmentIntact T e.val := by
  intro Y A free atoms view nativeY S M
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  let lower := layerSelectionLowestThin source.data.layers.bounds
  obtain ⟨nativeFull, nativeEmpty, nativeOrder, whole⟩ :=
    q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered lower sel.zetaU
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
    proposition1213Y_subset R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
  have sourceClosed := q1213_actual_Y_component_closed R source.wellFormed.linePathWellFormed.bondOrientation
    (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
  have convex := q1215_actual_thin_band_parent_convex source.data.incidence R empty ordered lower sel.zetaU
  have nativeInside : nativeY ⊆ view.atomsThinIio sel.zetaU :=
    fun a member => (middle a).mpr (sourceInside ((y a).mp member))
  have nativeClosed : ∀ a ∈ nativeY, ∀ b ∈ view.atomsThinIio sel.zetaU,
      free.incidence.BondAdjacent a b → b ∈ nativeY := by
    intro a inY b inMiddle adjacent
    apply (y b).mpr
    apply sourceClosed (atoms a).val ((y a).mp inY) (atoms b).val ((middle b).mp inMiddle)
    rcases adjacent with parent | child
    · exact Or.inl ((q1215_actual_free_convex_parent_iff source.data source.wellFormed A convex a b).mp parent)
    · exact Or.inr ((q1215_actual_free_convex_parent_iff source.data source.wellFormed A convex b a).mp child)
  obtain ⟨_full, carrier, entryForest, entryTop, _entryKeep, _entryFree, _entryFour⟩ :=
    half_none_forest_source source lowest full R empty ordered sel forestUpper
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
      source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) := by
    rw [outsideEq]
    exact q1215_actual_free_region_component_count_le source.data source.wellFormed A
      (R.atomsThinIio sel.zetaU \ Y) outsideInside
  obtain ⟨cuts, T, outside, sweep, P, trace, outsideStart, outsideEnd, sweepStart, sweepEnd,
    sweepSteps, two, start, remaining, steps, cost, budget, shapes, region, forest,
    noTop, keep, freeY, four, terminal, _segments⟩ :=
    q1217_none_component_inner_prefix free wfFree (generalCutOutputData_isRegular source.data source.wellFormed A regular true)
      (p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true) nativeFull view nativeEmpty nativeOrder
      sel.zetaU allBelow nativeY nativeInside nativeClosed nativeForest
  refine ⟨cuts, T, outside, sweep, P, trace, outsideStart, outsideEnd, sweepStart, sweepEnd,
    sweepSteps, two, start, remaining, steps, cost, budget.trans outsideCount, shapes, region,
    forest, noTop, keep, freeY, four, terminal, ?_⟩
  intro e nonempty intact
  exact q1217_full_degreeTwo_preserves_bottom_segment wfFree.linePathWellFormed wfFree.parentAcyclic
    (generalCutOutputData_isRegular source.data source.wellFormed A regular true) wfFree.atomsHaveTwoTopPorts
    wfFree.atomsHaveTwoBottomPorts nativeFull trace entryTop e nonempty intact


/-- On the actual none-band, every retained subset of original Y union
upper has its ambient full-component budget paid by original upper components. -/
private theorem half_none_full_component_budget
    (source : LabeledMolecule)
    (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    ∀ T : Finset free.incidence.Atom, T ⊆ nativeY ∪ view.atomsAtThin sel.zetaU →
      (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
          free.incidence.degreeIn Finset.univ a = 4) ∧
          free.incidence.toyBondComponentAtoms Finset.univ c ⊆ T)).card ≤
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) := by
  intro Y A free atoms view nativeY T inside
  let lower := layerSelectionLowestThin source.data.layers.bounds
  let hbond := source.wellFormed.linePathWellFormed.bondOrientation
  let native := (generalCutOutputData_wellFormed source.data source.wellFormed A true).linePathWellFormed.bondOrientation
  have yInside : Y ⊆ A := by
    intro a selected
    have strict := (R.mem_atomsThinIio sel.zetaU a).mp
      (proposition1213Y_subset R hbond (q1213BoundaryLines source sel.boundary)
        sel.lineSet none sel.zetaU selected)
    exact (R.mem_atomsThinIcc lower sel.zetaU a).mpr
      ⟨strict.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt strict.2⟩
  have upperInside : R.atomsAtThin sel.zetaU ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (layerSelectionLowestThin_le _ _) (ThinLayer.le_refl _)
  have originalAttached (a : source.data.incidence.Atom) (member : a ∈ Y) :
      (source.data.incidence.udBondsBetween hbond (source.data.incidence.componentOfAtomIn Y ⟨a, member⟩)
        (R.atomsAtThin sel.zetaU)).Nonempty :=
    q1213_actual_Y_upper_attachment R source.wellFormed.linePathWellFormed hbond empty ordered
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
      (by intro z impossible; cases impossible)
      (fun _ selected => (Finset.mem_filter.mp selected).2) ⟨a, member⟩
  have upperEq : view.atomsAtThin sel.zetaU =
      Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ R.atomsAtThin sel.zetaU) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber source.data source.wellFormed A true R empty sel.zetaU a
  have nativeAttached : ∀ a (member : a ∈ nativeY),
      (free.incidence.udBondsBetween native (free.incidence.componentOfAtomIn nativeY ⟨a, member⟩)
        (view.atomsAtThin sel.zetaU)).Nonempty := by
    rw [upperEq]
    exact q1215_actual_free_component_attachments source.data source.wellFormed hbond A Y
      (R.atomsAtThin sel.zetaU) yInside upperInside originalAttached
  have upperCount : free.incidence.bondComponentNumber (view.atomsAtThin sel.zetaU) ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) := by
    rw [upperEq]
    exact q1215_actual_free_region_component_count_le source.data source.wellFormed A (R.atomsAtThin sel.zetaU) upperInside
  exact (q1217_contained_full_components_le_attached_base native nativeY
    (view.atomsAtThin sel.zetaU) T inside nativeAttached).trans upperCount


/-- One actual complete none-band tally with original source Four budgets
and source-derived initial-link good pieces for all retained first segments. -/
theorem q1217_actual_half_none_complete_linked_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : source.data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry first.val →
        Sym2.mk first second ∈ free.links.linkPairFinset →
        ∃ sa ∈ T.steps,
          free.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData nativeD free.links) T) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
  intro Y A free atoms nativeY view entry nativeD
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  have regularFree := generalCutOutputData_isRegular source.data source.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ := q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, _shapes,
    region, forest, noTop, keep, _freeY, four, terminal, segments⟩ :=
    q1217_actual_half_none_inner_prefix source lowest regular noTwo full R empty ordered sel forestUpper
  have convex := q1215_actual_thin_band_parent_convex source.data.incidence R empty ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  have nativeReduction := q1218_actual_free_original_reductionOne source.data source.wellFormed regular A convex D reductionOne
  have forestRemaining : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation P.remaining :=
    remaining.symm ▸ forest
  have topRemaining : free.incidence.NoCTopFixedEndIn P.remaining P.remaining := remaining.symm ▸ noTop
  obtain ⟨tail, middle, noB, no44, tailBudget, fullStart, fullSteps, exactCost, good⟩ :=
    q1217_exists_actual_prefixed_forest_linked_tally free wfFree regularFree noTwoFree nativeFull
      wfFree.linePathWellFormed.bondOrientation P start forestRemaining topRemaining nativeD nativeReduction
  have count : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    half_none_full_component_budget source R empty ordered sel P.remaining (remaining.symm ▸ region)
  have paid := tailBudget.trans count
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, paid, fullStart, fullSteps, exactCost, ?_, ?_⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [exactCost]
    exact Nat.add_le_add prefixBudget paid

  · intro first second distinct firstNonempty secondNonempty intact linked
    apply good first second distinct firstNonempty secondNonempty _ linked
    rw [remaining]
    exact segments first firstNonempty intact

end Boltzmann.HardSphere
