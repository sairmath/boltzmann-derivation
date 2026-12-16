module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNormalization
public import Boltzmann.Molecule.Cutting.Prop1218LowerFullSingle
public import Boltzmann.Molecule.Cutting.Prop1218LowerFullBudget

/-!
# The full-component Four cut followed by the actual finite repair

The source full component constructs the initial Four and single-loss
geometry. Its actual normalization is invoked once, costs zero Four,
and ends proper. The literal complete cycle costs exactly one Four;
the selected atom's removed full component pays that cost.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- One complete source-produced full-component cycle, with exact Four
count and a strict decrease of the actual full-component budget. -/
theorem p1218_lower_full_normalize_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S)
    (full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n)) :
    ∃ N P : M.proposition1217Run,
      N.start = S \ {n} ∧
      M.proposition1218LowerRepairTrace hbond (S \ {n}) N.steps N.remaining ∧
      P.start = S ∧ P.steps = (S, {n}) :: N.steps ∧ P.remaining = N.remaining ∧
      P.remaining ⊆ S \ {n} ∧ P.remaining.card < S.card ∧
      M.proposition1218StageThreeOvProper hbond P.remaining P.remaining ∧
      M.proposition1218LowerNearProper hbond S P.remaining ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 1 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
        N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (∀ q ∈ P.remaining, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4) ∧
      (M.p1218_fullLowerComponents P.remaining P.remaining).card + 1 ≤
        (M.p1218_fullLowerComponents S S).card := by
  classical
  obtain ⟨shape, initial⟩ := p1218_lower_full_single_nearProper path acyclic regular noTwo hbond
    proper member full
  obtain ⟨N, nStart, trace, nProper, nState, nShapes, nFour, nDegrees, nTerminal, _nCost⟩ :=
    p1218_lower_normalization_exists path acyclic regular noTwo initial
  have elementary := M.pieceIsElementary_of_pieceIsFour shape
  let P := M.p1218_prependSingleton S n N nStart member elementary
  have remaining : P.remaining = N.remaining :=
    p1218_prependSingleton_remaining S n N nStart member elementary
  have subset : P.remaining ⊆ S \ {n} := by
    rw [remaining]
    have sub := p1218_remaining_subset N.start N.steps
    change N.remaining ⊆ N.start at sub
    rw [nStart] at sub
    exact sub
  have smaller : P.remaining.card < S.card := by
    apply lt_of_le_of_lt (Finset.card_le_card subset)
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr member)
    simp only [Finset.card_singleton] at size
    omega
  have noPair : ¬ M.PieceIsThirtyThree S {n} := fun pair =>
    M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour shape)
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
  have count : P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    change ((S, {n}) :: N.steps).countP _ = _
    simp [noPair]
  refine ⟨N, P, nStart, trace, rfl, rfl, remaining, subset, smaller, ?_, ?_, ?_, ?_,
    count, ?_, ?_, ?_⟩
  · rw [remaining]
    exact nProper
  · rw [remaining]
    exact nState
  · intro sa entry
    change sa ∈ (S, {n}) :: N.steps at entry
    rcases List.mem_cons.mp entry with rfl | entry
    · exact Or.inr (Or.inl shape)
    · rcases nShapes sa entry with three | pair
      · exact Or.inl three
      · exact Or.inr (Or.inr pair)
  · change ((S, {n}) :: N.steps).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 1
    change N.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0 at nFour
    simp only [List.countP_cons, shape, decide_true, ite_true, nFour]
  · intro sa entry
    change sa ∈ (S, {n}) :: N.steps at entry
    rcases List.mem_cons.mp entry with rfl | entry
    · exact proper.2.1
    · exact nDegrees sa entry
  · rw [remaining]
    exact nTerminal
  · apply p1218_fullComponents_drop_of_removed_full_atom path regular top bottom
      (fun _ alive => (Finset.mem_sdiff.mp (subset alive)).1) member ?_ full
    intro alive
    exact (Finset.mem_sdiff.mp (subset alive)).2 (Finset.mem_singleton_self n)

end Boltzmann.Molecule.RawIncidence
