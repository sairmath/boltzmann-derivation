module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneCloseTally
public import Boltzmann.Estimates.Prop1217ActualUniformPrefixedClose
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext

/-!
# The same uniform actual cutting retains all permitted shapes

Retain the prefix shapes already proved by the actual outside cutting
and degree-two sweep.  The same forest tail's zero exceptional counts
supply its permitted shapes.  Thus ONE complete actual tally has these
shapes before every physical state and candidate, together with the
unchanged Four budgets and uniform close witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original source constructs one complete actual tally, independent
of physical data, with the original Four budgets and uniform close goodness. -/
theorem q1217_actual_half_none_uniform_shape_close_tally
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
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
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
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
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
  intro Y A free atoms nativeY view entry
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  have regularFree := generalCutOutputData_isRegular source.data source.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ := q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, prefixShapes,
    region, forest, noTop, keep, _freeY, four, terminal, segments⟩ :=
    q1217_actual_half_none_inner_prefix source lowest regular noTwo full R empty ordered sel forestUpper
  have convex := q1215_actual_thin_band_parent_convex source.data.incidence R empty ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  have forestRemaining : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation P.remaining :=
    remaining.symm ▸ forest
  have topRemaining : free.incidence.NoCTopFixedEndIn P.remaining P.remaining := remaining.symm ▸ noTop
  obtain ⟨tail, middle, noB, no44, tailBudget, fullStart, fullSteps, exactCost, good⟩ :=
    q1217_exists_actual_uniform_prefixed_forest_close_tally free wfFree regularFree noTwoFree nativeFull
      wfFree.linePathWellFormed.bondOrientation P start forestRemaining topRemaining
  have count : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_half_none_full_component_budget source R empty ordered sel P.remaining (remaining.symm ▸ region)
  have paid := tailBudget.trans count
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, paid, fullStart, fullSteps, exactCost, ?_, ?_, ?_⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [exactCost]
    exact Nat.add_le_add prefixBudget paid

  · intro sa member
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · exact prefixShapes sa before
    · rcases tail.elementary sa later with two | three | four | pair | pair44
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_contra absent
        exact (List.countP_eq_zero.mp noB sa later) (decide_eq_true ⟨pair, absent⟩)
      · exact False.elim ((List.countP_eq_zero.mp no44 sa later) (decide_eq_true pair44))

  · intro d D presentations contact reductionOne nativeD
    have nativeReduction := q1218_actual_free_original_reductionOne source.data source.wellFormed regular A convex D reductionOne
    let nativePresentations := wfFree.definition73AtomBranchPresentationFamily
    have nativeContact := q1217_actual_output_regularContact source.data source.wellFormed A true
      D presentations contact nativePresentations
    intro first second distinct firstNonempty secondNonempty intact close
    apply good d nativeD nativePresentations nativeContact nativeReduction first second distinct firstNonempty secondNonempty _ close
    rw [remaining]
    exact segments first firstNonempty intact

end Boltzmann.HardSphere
