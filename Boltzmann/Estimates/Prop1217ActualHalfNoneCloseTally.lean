module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneInnerPrefix
public import Boltzmann.Estimates.Prop1217ActualPrefixedForestClose
public import Boltzmann.Estimates.Prop1217ActualOutputInheritedFactor

/-!
# The corrected source produces a complete physical close-pair tally

Original contact and Reduction 1 are transported to the SAME actual free
band. The source constructs the outside prefix, degree-two sweep and
forest-UP tail, with original component budgets. Only the first supported
bottom segment needs entry intactness: the partner may already be cut,
in which case the SAME complete tally supplies its genuine earlier history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- On the actual none-band, every retained subset of original Y union
upper has its ambient full-component budget paid by original upper components. -/
theorem q1217_actual_half_none_full_component_budget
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
and source-derived physical close-pair good pieces for all retained first segments. -/
theorem q1217_actual_half_none_complete_close_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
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
        dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
        ∃ sa ∈ T.steps,
          free.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData nativeD T) ∧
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
  let nativePresentations := wfFree.definition73AtomBranchPresentationFamily
  have nativeContact := q1217_actual_output_regularContact source.data source.wellFormed A true
    D presentations contact nativePresentations
  obtain ⟨tail, middle, noB, no44, tailBudget, fullStart, fullSteps, exactCost, good⟩ :=
    q1217_exists_actual_prefixed_forest_close_tally free wfFree regularFree noTwoFree nativeFull
      wfFree.linePathWellFormed.bondOrientation P start forestRemaining topRemaining nativeD nativePresentations nativeContact nativeReduction
  have count : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_half_none_full_component_budget source R empty ordered sel P.remaining (remaining.symm ▸ region)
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

  · intro first second distinct firstNonempty secondNonempty intact close
    apply good first second distinct firstNonempty secondNonempty _ close
    rw [remaining]
    exact segments first firstNonempty intact

end Boltzmann.HardSphere
