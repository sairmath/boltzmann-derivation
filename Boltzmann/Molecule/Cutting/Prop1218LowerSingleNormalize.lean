module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNormalization

/-!
# One full source-produced cycle of Definition 13.12(8)

Choose an actual degree-three atom in a proper lower state, cut it, and
run the priority-respecting finite (4)--(5) normalization. Both Runs and
their literal concatenation are retained. The complete cycle strictly
decreases the carrier, ends proper, costs no Four, and allows general
33A/33B output with the original reference fixed throughout its repair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The selected singleton and its full actual repair form one original
Run. Its terminal properness, zero Four, counts and intermediate geometry
are source-derived conclusions. -/
theorem p1218_lower_single_normalize_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S) (three : M.degreeIn S n = 3) :
    ∃ N P : M.proposition1217Run,
      N.start = S \ {n} ∧
      M.proposition1218LowerRepairTrace hbond (S \ {n}) N.steps N.remaining ∧
      P.start = S ∧ P.steps = (S, {n}) :: N.steps ∧ P.remaining = N.remaining ∧
      P.remaining ⊆ S \ {n} ∧ P.remaining.card < S.card ∧
      M.proposition1218StageThreeOvProper hbond P.remaining P.remaining ∧
      M.proposition1218LowerNearProper hbond S P.remaining ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
        N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (∀ q ∈ P.remaining, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4) ∧
      S.card ≤ P.remaining.card + 1 +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
  classical
  have initial := p1218_lower_proper_single_nearProper path acyclic regular noTwo hbond
    proper member three
  obtain ⟨N, nStart, trace, nProper, nState, nShapes, nFour, nDegrees, nTerminal, nCost⟩ :=
    p1218_lower_normalization_exists path acyclic regular noTwo initial
  have shape := M.pieceIsThree_of_degreeIn_eq_three path regular three
  have elementary := M.pieceIsElementary_of_pieceIsThree shape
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
  have noFour : ¬ M.PieceIsFour S {n} := fun four =>
    M.false_of_pieceIsSingleOfDegree (M.pieceIsSingleOfDegree_of_pieceIsThree shape)
      (M.pieceIsSingleOfDegree_of_pieceIsFour four) (by decide)
  have noPair : ¬ M.PieceIsThirtyThree S {n} := fun pair =>
    M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree shape)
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
    · exact Or.inl shape
    · exact nShapes sa entry
  · change ((S, {n}) :: N.steps).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
    change N.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0 at nFour
    simpa only [List.countP_cons, noFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      using nFour
  · intro sa entry
    change sa ∈ (S, {n}) :: N.steps at entry
    rcases List.mem_cons.mp entry with rfl | entry
    · exact proper.2.1
    · exact nDegrees sa entry
  · rw [remaining]
    exact nTerminal
  · rw [remaining, count]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr member)
    simp only [Finset.card_singleton] at size
    omega

end Boltzmann.Molecule.RawIncidence
