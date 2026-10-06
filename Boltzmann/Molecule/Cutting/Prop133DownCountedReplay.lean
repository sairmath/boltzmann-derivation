module

public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneTally

/-!
# Exact pair counts in the original DOWN replay

Record every nonempty original DOWN step at its actual remaining state.
Only empty bookkeeping transitions are omitted. The elementary replay
keeps both counters of the same counted execution: Four and 33A.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Literal chronological recording of original DOWN, with empty
bookkeeping transitions retained in the trace but omitted from the list. -/
inductive proposition133DownRecordedRun (M : RawIncidence) :
    DownState M → List (Finset M.Atom × Finset M.Atom) → DownState M → Prop
  | nil (st : DownState M) : proposition133DownRecordedRun M st [] st
  | bookkeeping {st next fin : DownState M} {B : Finset M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom)}
      (step : M.DownStep st B next) (empty : B = ∅)
      (tail : proposition133DownRecordedRun M next steps fin) :
      proposition133DownRecordedRun M st steps fin
  | cut {st next fin : DownState M} {B : Finset M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom)}
      (step : M.DownStep st B next) (nonempty : B.Nonempty)
      (tail : proposition133DownRecordedRun M next steps fin) :
      proposition133DownRecordedRun M st ((st.remaining, B) :: steps) fin

private theorem step_remaining {st next : DownState M} {B : Finset M.Atom}
    (step : M.DownStep st B next) : next.remaining = st.remaining \ B := by
  cases step <;> ext a <;>
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto

private theorem singleton_four_iff
    (path : M.LinePathWellFormed) (regular : M.IsRegular) (S : Finset M.Atom) (n : M.Atom) :
    M.PieceIsFour S {n} ↔ M.degreeIn S n = 4 := by
  constructor
  · rintro ⟨a, equal, degree⟩
    have same : n = a := Finset.singleton_inj.mp equal
    subst a
    rwa [M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)] at degree
  · intro degree
    exact ⟨n, rfl, (M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)).trans degree⟩

private theorem singleton_not_pair (S : Finset M.Atom) (n : M.Atom) :
    ¬ M.PieceIsThirtyThreeA S {n} := by
  intro pair
  have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
  rw [Finset.card_singleton] at card
  omega

/-- Replay this same counted DOWN run with its exact Four and 33A
counters, chronological trace, and pointwise exclusion of 33B and 44. -/
theorem p133_downCountedRun_elementary_replay
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {st fin : DownState M} {t f p : ℕ} (run : M.DownCountedRun st fin t f p) :
    M.DownInvariant st → M.MonoDownProperty st →
    ∃ R : M.proposition1217Run, R.start = st.remaining ∧ R.remaining = fin.remaining ∧
      M.proposition133DownRecordedRun st R.steps fin ∧ R.fourCount = f ∧
      (R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) = p ∧
      ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  classical
  have prepend {st next fin : DownState M} {B : Finset M.Atom}
      (step : M.DownStep st B next) (inv : M.DownInvariant st) (mono : M.MonoDownProperty st)
      (nonempty : B.Nonempty) (R : M.proposition1217Run) (start : R.start = next.remaining)
      (recorded : M.proposition133DownRecordedRun next R.steps fin)
      (excluded : ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) :
      ∃ Q : M.proposition1217Run, Q.start = st.remaining ∧ Q.remaining = R.remaining ∧
        M.proposition133DownRecordedRun st Q.steps fin ∧
        Q.fourCount = R.fourCount + (if decide (M.PieceIsFour st.remaining B) then 1 else 0) ∧
        (Q.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) =
          (R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) +
            (if decide (M.PieceIsThirtyThreeA st.remaining B) then 1 else 0) ∧
        ∀ sa ∈ Q.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    have elementary := M.d122a_downStep_pieceIsElementary path acyclic regular top bottom noTwo step inv mono nonempty
    have subset : B ⊆ st.remaining := fun _ member => M.downMem_remaining_of_mem_cut step inv member
    let Q := M.p1218_upPrependPiece st.remaining B R (start.trans (step_remaining step)) subset elementary
    refine ⟨Q, rfl, p1218_upPrependPiece_remaining _ _ _ _ _ _,
      proposition133DownRecordedRun.cut step nonempty recorded, ?_, ?_, ?_⟩
    · exact List.countP_cons
    · exact List.countP_cons
    · intro sa member
      change sa ∈ (st.remaining, B) :: R.steps at member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨M.d122a_downStep_not_pieceIsThirtyThreeB path acyclic regular top bottom noTwo step inv mono nonempty,
          M.d122a_downStep_not_pieceIsFortyFour path acyclic regular top bottom noTwo step inv mono nonempty⟩
      · exact excluded sa member
  induction run with
  | nil st =>
      intro _ _
      exact ⟨M.p1218_emptyRun st.remaining, rfl, rfl, .nil st, rfl, rfl,
        fun _ member => False.elim (List.not_mem_nil member)⟩
  | @bookkeeping st next fin B t f p step empty tail ih =>
      intro inv mono
      obtain ⟨R, start, finish, recorded, four, pair, excluded⟩ :=
        ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have unchanged : next.remaining = st.remaining := by
        simpa only [empty, Finset.sdiff_empty] using step_remaining step
      exact ⟨R, start.trans unchanged, finish, .bookkeeping step empty recorded, four, pair, excluded⟩
  | @cutTwo st next fin B t f p n step singleton degree tail ih =>
      intro inv mono
      obtain ⟨R, start, finish, recorded, four, pair, excluded⟩ :=
        ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have nonempty : B.Nonempty := singleton.symm ▸ Finset.singleton_nonempty n
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qPair, qExcluded⟩ :=
        prepend step inv mono nonempty R start recorded excluded
      have notFour : ¬ M.PieceIsFour st.remaining B := by
        rw [singleton, singleton_four_iff path regular]
        omega
      have notPair : ¬ M.PieceIsThirtyThreeA st.remaining B := singleton.symm ▸ singleton_not_pair st.remaining n
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, ?_, qExcluded⟩
      · simpa only [four, notFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qFour
      · simpa only [pair, notPair, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qPair
  | @cutThree st next fin B t f p n step singleton degree tail ih =>
      intro inv mono
      obtain ⟨R, start, finish, recorded, four, pair, excluded⟩ :=
        ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have nonempty : B.Nonempty := singleton.symm ▸ Finset.singleton_nonempty n
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qPair, qExcluded⟩ :=
        prepend step inv mono nonempty R start recorded excluded
      have notFour : ¬ M.PieceIsFour st.remaining B := by
        rw [singleton, singleton_four_iff path regular]
        omega
      have notPair : ¬ M.PieceIsThirtyThreeA st.remaining B := singleton.symm ▸ singleton_not_pair st.remaining n
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, ?_, qExcluded⟩
      · simpa only [four, notFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qFour
      · simpa only [pair, notPair, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qPair
  | @cutFour st next fin B t f p n step singleton degree tail ih =>
      intro inv mono
      obtain ⟨R, start, finish, recorded, four, pair, excluded⟩ :=
        ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have nonempty : B.Nonempty := singleton.symm ▸ Finset.singleton_nonempty n
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qPair, qExcluded⟩ :=
        prepend step inv mono nonempty R start recorded excluded
      have isFour : M.PieceIsFour st.remaining B := singleton.symm ▸
        (singleton_four_iff path regular st.remaining n).mpr degree
      have notPair : ¬ M.PieceIsThirtyThreeA st.remaining B := singleton.symm ▸ singleton_not_pair st.remaining n
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, ?_, qExcluded⟩
      · simpa only [four, isFour, decide_true, ite_true] using qFour
      · simpa only [pair, notPair, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qPair
  | @cutPair st next fin B t f p m k step atoms different tail ih =>
      intro inv mono
      obtain ⟨R, start, finish, recorded, four, pair, excluded⟩ :=
        ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have card : B.card = 2 := atoms.symm ▸ Finset.card_pair different
      have nonempty : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨Q, qStart, qFinish, qRecorded, qFour, qPair, qExcluded⟩ :=
        prepend step inv mono nonempty R start recorded excluded
      have notFour : ¬ M.PieceIsFour st.remaining B := fun four => by
        have one := M.card_eq_one_of_pieceIsFour four
        omega
      have isPair : M.PieceIsThirtyThreeA st.remaining B := by
        rcases M.d122a_downStep_pieceShape path acyclic regular top bottom noTwo step inv mono nonempty with
          two | three | four | pair
        · have one := M.card_eq_one_of_pieceIsTwo two; omega
        · have one := M.card_eq_one_of_pieceIsThree three; omega
        · exact False.elim (notFour four)
        · exact pair
      refine ⟨Q, qStart, qFinish.trans finish, qRecorded, ?_, ?_, qExcluded⟩
      · simpa only [four, notFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using qFour
      · simpa only [pair, isPair, decide_true, ite_true] using qPair

end Boltzmann.Molecule.RawIncidence
