module

public import Boltzmann.Molecule.Section14RecordedFreeReference

/-!
# Free-reference creators in the literal original replay

Original replay need not itself be a DOWN state machine. Its existing
run fields certify the same chronological remaining sets. Locate the
first fixing cut in that list and reuse the established creator geometry.
This supplies original references for the actual Choice 2 replay blocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem remaining_subset (M : RawIncidence) (start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    M.proposition1217Remaining start steps ⊆ start := by
  induction steps generalizing start with
  | nil => exact Finset.Subset.refl _
  | cons entry rest ih => exact (ih (start \ entry.2)).trans Finset.sdiff_subset

private theorem fixing_cut (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    ∀ (start : Finset M.Atom),
    steps.IsChain (fun a b => b.1 = a.1 \ a.2) →
    (∀ entry ∈ steps.head?, entry.1 = start) →
    ∀ port : M.Port,
    M.portAtom port ∈ M.proposition1217Remaining start steps →
    M.portForm start port ≠ .nonemptyEnd .fixed →
    M.portForm (M.proposition1217Remaining start steps) port = .nonemptyEnd .fixed →
    ∃ (pre post : List (Finset M.Atom × Finset M.Atom)) (S A : Finset M.Atom),
      steps = pre ++ (S, A) :: post ∧ M.portForm S port ≠ .nonemptyEnd .fixed ∧
      M.portForm (S \ A) port = .nonemptyEnd .fixed ∧ M.portAtom port ∈ S \ A := by
  induction steps with
  | nil =>
      intro start _ _ port _ initial fixed
      exact False.elim (initial fixed)
  | cons entry rest ih =>
      intro start chain head port survives initial fixed
      have first : entry.1 = start := head entry (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      rw [← first] at survives initial fixed
      change M.portAtom port ∈ M.proposition1217Remaining (entry.1 \ entry.2) rest at survives
      change M.portForm (M.proposition1217Remaining (entry.1 \ entry.2) rest) port = _ at fixed
      by_cases now : M.portForm (entry.1 \ entry.2) port = .nonemptyEnd .fixed
      · exact ⟨[], rest, entry.1, entry.2, rfl, initial, now,
          remaining_subset M _ _ survives⟩
      · obtain ⟨pre, post, S, A, record, before, after, alive⟩ :=
          ih (entry.1 \ entry.2) tail link port survives now fixed
        exact ⟨entry :: pre, post, S, A, by rw [record]; rfl, before, after, alive⟩

private theorem run_creator (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (R : M.proposition1217Run)
    (threes : ∀ entry ∈ R.steps, M.PieceIsThree entry.1 entry.2)
    {port : M.Port} (survives : M.portAtom port ∈ R.remaining)
    (initial : M.portForm R.start port ≠ .nonemptyEnd .fixed)
    (fixed : M.portForm R.remaining port = .nonemptyEnd .fixed) :
    ∃ (pre post : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
      (creator : M.Atom) (facing : M.Port),
      R.steps = pre ++ (S, {creator}) :: post ∧ M.PieceIsThree S {creator} ∧
      M.portAtom facing = creator ∧ M.SameMaximalOvSegment (M.portEdge port) (M.portEdge facing) ∧
      M.SeesAtom facing (M.portAtom port) ∧ M.SegmentIntact S (M.portEdge port) ∧
      creator ≠ M.portAtom port ∧ ((CutComponent.remainderOf M S).piece {creator}).IsFreePort facing := by
  obtain ⟨pre, post, S, A, equality, notFixed, becomesFixed, alive⟩ :=
    fixing_cut M R.steps R.start R.chain R.head port survives initial fixed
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


/-- The same original chronological replay supplies the earlier free
reference and proves its creator has already been removed. -/
theorem section14_run_created_reference (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (R : M.proposition1217Run)
    (threes : ∀ entry ∈ R.steps, M.PieceIsThree entry.1 entry.2)
    {fixed : M.Port} (survives : M.portAtom fixed ∈ R.remaining)
    (initial : M.portForm R.start fixed ≠ .nonemptyEnd .fixed)
    (form : M.portForm R.remaining fixed = .nonemptyEnd .fixed) :
    ∃ ref : Section14FreeReference M R.steps,
      M.SameMaximalOvSegment (M.portEdge fixed) (M.portEdge ref.port) ∧
      ref.creator ∉ R.remaining := by
  obtain ⟨before, after, S, creator, port, record, three, owner, same, sees, intact, different, free⟩ :=
    run_creator M path acyclic regular R threes survives initial form
  let ref : Section14FreeReference M R.steps :=
    ⟨before, S, creator, after, port, record, three, owner, free, fun _ fixed fixedOwner fixedForm isO =>
      M.section14_creator_not_serial path regular owner fixedOwner different sees
        ((M.segmentIntact_congr S same).mp intact) fixedForm isO⟩
  refine ⟨ref, same, ?_⟩
  change creator ∉ M.proposition1217Remaining R.start R.steps
  rw [record, proposition1217_remaining_append]
  change creator ∉ M.proposition1217Remaining
    (M.proposition1217Remaining R.start before \ {creator}) after
  intro alive
  exact (Finset.mem_sdiff.mp (remaining_subset M _ _ alive)).2 (Finset.mem_singleton_self _)

end
end Boltzmann.Molecule.RawIncidence
