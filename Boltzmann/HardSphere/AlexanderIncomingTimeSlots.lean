module

public import Boltzmann.HardSphere.AlexanderTraversalEdgeSlots

/-!
# Exhaustive incoming time slots on a literal line traversal

A finite nonempty event list places any observation before its first event,
between two consecutive events (open on the left and closed on the right),
or after its last event. Literal constructor induction recovers the named
bond in the consecutive case. Neither cardinality matching nor an assumed
slot-to-edge correspondence is used. Event chronology is not needed for
this coverage lemma; the physical flight theorems retain it separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Every time lies in an initial, consecutive incoming, or final slot of
a nonempty actual event list. The right event itself is in the incoming slot. -/
theorem alexander_list_incoming_slot {α β : Type*} [LinearOrder β]
    (time : α → β) (t : β) (first : α) (rest : List α) :
    t ≤ time first ∨
      (∃ before after a b, first :: rest = before ++ a :: b :: after ∧
        time a < t ∧ t ≤ time b) ∨
      (∃ before last, first :: rest = before ++ [last] ∧ time last < t) := by
  induction rest generalizing first with
  | nil =>
      by_cases before : t ≤ time first
      · exact Or.inl before
      · exact Or.inr (Or.inr ⟨[], first, rfl, lt_of_not_ge before⟩)
  | cons next rest ih =>
      by_cases before : t ≤ time first
      · exact Or.inl before
      · rcases ih next with beforeNext | ⟨prior, suffix, a, b, split, lower, upper⟩ |
          ⟨prior, last, split, lower⟩
        · exact Or.inr (Or.inl ⟨[], rest, first, next, rfl, lt_of_not_ge before, beforeNext⟩)
        · exact Or.inr (Or.inl ⟨first :: prior, suffix, a, b,
            by simp only [List.cons_append, split], lower, upper⟩)
        · exact Or.inr (Or.inr ⟨first :: prior, last,
            by simp only [List.cons_append, split], lower⟩)

namespace RawIncidence.LineTraversal

/-- A displayed final list atom is the traversal's actual final constructor atom. -/
theorem alexander_lastAtom_eq_of_split {M : RawIncidence}
    {lower upper : M.Edge} {start : M.Atom} (walk : M.LineTraversal lower start upper)
    {before : List M.Atom} {last : M.Atom} (split : walk.atoms = before ++ [last]) :
    walk.lastAtom = last := by
  obtain ⟨prior, ownSplit⟩ := walk.alexander_atoms_eq_append_last
  have equal := congrArg List.getLast? (ownSplit.symm.trans split)
  simpa using equal

/-- Consecutive recorded atoms have their actual oriented bond in the
same edge list, rather than an edge selected from a matching count. -/
theorem alexander_bond_of_consecutive {M : RawIncidence}
    {lower upper : M.Edge} {start : M.Atom} (walk : M.LineTraversal lower start upper)
    (before after : List M.Atom) (first second : M.Atom)
    (split : walk.atoms = before ++ first :: second :: after) :
    ∃ edge ∈ walk.edges, M.ParentVia edge second first := by
  induction walk generalizing before with
  | finish serial =>
      have lengths := congrArg List.length split
      simp only [atoms, List.length_append, List.length_cons, List.length_nil] at lengths
      omega
  | @step lower bond upper child parent serial parentVia rest ih =>
      cases before with
      | nil =>
          obtain ⟨tail, restSplit⟩ := rest.exists_atoms_tail
          simp only [atoms, List.nil_append, restSplit, List.cons.injEq] at split
          obtain ⟨rfl, rfl, _⟩ := split
          exact ⟨bond, by simp only [edges, List.mem_cons]; exact Or.inr rest.incoming_mem_edges,
            parentVia⟩
      | cons atom before =>
          simp only [atoms, List.cons_append, List.cons.injEq] at split
          obtain ⟨edge, member, endpoints⟩ := ih before split.2
          exact ⟨edge, by simp only [edges, List.mem_cons]; exact Or.inr member, endpoints⟩

end RawIncidence.LineTraversal
end Boltzmann.Molecule
