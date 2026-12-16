module

public import Boltzmann.Molecule.Section14DownFirstPair

/-!
# Locate the three-piece that created an actual first-pair fixed port

The literal recorded prefix contains only three-pieces. A port surviving
that prefix, initially nonfixed and finally fixed, therefore has an earlier
three-piece creator. The facing port is proved free in that creator's piece.
This is the chronology needed by Section 14.3 Point 5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem step_remaining {M : RawIncidence} {st next : DownState M} {A : Finset M.Atom}
    (step : M.DownStep st A next) : next.remaining = st.remaining \ A := by
  cases step <;> ext atom <;>
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto

private theorem final_subset {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) : fin.remaining ⊆ st.remaining := by
  induction run with
  | nil _ => exact Finset.Subset.refl _
  | bookkeeping step _ _ ih => exact ih.trans (M.downStep_remaining_subset step)
  | cut step _ _ ih => exact ih.trans (M.downStep_remaining_subset step)

private theorem fixing_step {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) {port : M.Port}
    (survives : M.portAtom port ∈ fin.remaining)
    (initial : M.portForm st.remaining port ≠ .nonemptyEnd .fixed)
    (fixed : M.portForm fin.remaining port = .nonemptyEnd .fixed) :
    ∃ (pre post : List (Finset M.Atom × Finset M.Atom)) (S A : Finset M.Atom),
      steps = pre ++ (S, A) :: post ∧ M.portForm S port ≠ .nonemptyEnd .fixed ∧
      M.portForm (S \ A) port = .nonemptyEnd .fixed ∧ M.portAtom port ∈ S \ A := by
  induction run with
  | nil _ => exact False.elim (initial fixed)
  | @bookkeeping st next fin A steps step empty tail ih =>
      have unchanged : next.remaining = st.remaining := by
        rw [step_remaining step, empty, Finset.sdiff_empty]
      exact ih survives (unchanged.symm ▸ initial) fixed
  | @cut st next fin A steps step nonempty tail ih =>
      by_cases nowFixed : M.portForm next.remaining port = .nonemptyEnd .fixed
      · refine ⟨[], steps, st.remaining, A, rfl, initial, ?_, ?_⟩
        · rwa [← step_remaining step]
        · rw [← step_remaining step]
          exact final_subset tail survives
      · obtain ⟨pre, post, S, B, equality, notFixed, becomesFixed, alive⟩ :=
          ih survives nowFixed fixed
        exact ⟨(st.remaining, A) :: pre, post, S, B, by rw [equality]; rfl,
          notFixed, becomesFixed, alive⟩

/-- An actual newly fixed port at the first pair comes from a prior
three-piece cut. Its facing original port is free in that very piece.
Only the literal recorded prefix and its proved three-piece shapes are used. -/
theorem section14_down_fixed_port_creator (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {st fin : DownState M} {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin)
    (threes : ∀ entry ∈ steps, M.PieceIsThree entry.1 entry.2)
    {port : M.Port} (survives : M.portAtom port ∈ fin.remaining)
    (initial : M.portForm st.remaining port ≠ .nonemptyEnd .fixed)
    (fixed : M.portForm fin.remaining port = .nonemptyEnd .fixed) :
    ∃ (pre post : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
      (creator : M.Atom) (facing : M.Port),
      steps = pre ++ (S, {creator}) :: post ∧ M.PieceIsThree S {creator} ∧
      M.portAtom facing = creator ∧ M.SameMaximalOvSegment (M.portEdge port) (M.portEdge facing) ∧
      M.SeesAtom facing (M.portAtom port) ∧ M.SegmentIntact S (M.portEdge port) ∧
      creator ≠ M.portAtom port ∧ ((CutComponent.remainderOf M S).piece {creator}).IsFreePort facing := by
  obtain ⟨pre, post, S, A, equality, notFixed, becomesFixed, alive⟩ :=
    fixing_step run survives initial fixed
  have shape := threes (S, A) (by rw [equality]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨creator, singleton, _⟩ := shape
  change A = {creator} at singleton
  subst A
  rw [Finset.sdiff_singleton_eq_erase] at becomesFixed alive
  have newPort : port ∈ M.newlyFixedPortsAt S (S.erase creator) (M.portAtom port) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, notFixed, becomesFixed⟩
  obtain ⟨intact, _, inSegment⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase newPort
  have different : creator ≠ M.portAtom port := fun equal => (Finset.mem_erase.mp alive).1 equal.symm
  obtain ⟨facing, atCreator, same, sees⟩ :=
    M.exists_port_seesAtom_of_mem_segmentAtoms path acyclic inSegment different
  refine ⟨pre, post, S, creator, facing, equality,
    threes (S, {creator}) (by rw [equality]; exact List.mem_append_right _ List.mem_cons_self),
    atCreator, same, sees, intact, different, ?_⟩
  refine ⟨by rw [CutComponent.piece_atoms, atCreator]; exact Finset.mem_singleton_self _, ?_⟩
  rw [CutComponent.piece_remainderOf_portForm M path acyclic regular _ _
    (by rw [atCreator]; exact Finset.mem_singleton_self _)]
  have facingIntact : M.SegmentIntact S (M.portEdge facing) := (M.segmentIntact_congr _ same).mp intact
  have notSingleton : ¬ M.SegmentIntact {creator} (M.portEdge facing) := by
    intro allInside
    have inside := allInside (by rw [← M.segmentAtoms_congr same]; exact M.portAtom_mem_segmentAtoms port)
    exact different (Finset.mem_singleton.mp inside).symm
  apply M.piecePortForm_eq_free facingIntact notSingleton
  rintro ⟨target, inSingleton, distinct, _⟩
  exact distinct ((Finset.mem_singleton.mp inSingleton).trans atCreator.symm)

end
end Boltzmann.Molecule.RawIncidence
