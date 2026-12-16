module

public import Boltzmann.Estimates.Prop1217ActualNoneUpperBudget
public import Boltzmann.Estimates.Prop1217ActualPrefixedForestLinks
public import Boltzmann.Estimates.Prop1218ActualFreeReductionOne

/-!
# Original none source produces one complete linked forest cutting

Construct the actual free-band prefix from the original selector/Y, then
append the actual retained-forest UP tail. Original attachments pay the
tail's Four count; the prefix is paid by original outside components.
Reduction 1 is transported from the SAME original physical D. Retained
and already-cut linked partners share this complete tally and its history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- One actual complete none-band tally with original source Four budgets
and source-derived initial-link good pieces for all retained first segments. -/
theorem q1217_actual_none_complete_linked_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ H : Finset data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ H →
        data.incidence.PieceIsThirtyThreeA H B → data.incidence.IsGoodPiece H B D) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) sel.zetaU
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact P.remaining first.val →
        Sym2.mk first second ∈ free.links.linkPairFinset →
        ∃ sa ∈ T.steps,
          free.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData nativeD free.links) T) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
  intro Y A free atoms nativeY nativeD
  let view := q1215_actual_output_thin_refinement data wf A true R
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ := q1215_actual_free_band_thin_source data wf full R ordered
    (layerSelectionLowestThin data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, _shapes,
    region, forest, noTop, keep, _freeY, four, terminal, _segments⟩ :=
    q1217_actual_none_inner_prefix data wf regular noTwo full R empty ordered sel forestUpper
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered
    (layerSelectionLowestThin data.layers.bounds) sel.zetaU
  have nativeReduction := q1218_actual_free_original_reductionOne data wf regular A convex D reductionOne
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
      data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_none_full_component_budget data wf R empty ordered sel P.remaining (remaining.symm ▸ region)
  have paid := tailBudget.trans count
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, paid, fullStart, fullSteps, exactCost, ?_, good⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [exactCost]
    exact Nat.add_le_add prefixBudget paid

end Boltzmann.HardSphere
