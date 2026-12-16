module

public import Boltzmann.Molecule.LinePath

/-!
# Exact restriction of actual oriented particle-line traversals

The actual constructors of Definition 3.1(2) permit stopping at any
recorded serial transition: the terminal edge of a LineTraversal need
not yet have end form. Thus a nonempty consecutive atom block determines
a genuine ambient subtraversal, including both of its original boundary
edges. Its exact edge list is the aligned original list slice.

No target raw incidence, finite renaming, target well-formedness, layer
membership, or desired edge-fiber exhaustion is assumed or concluded.
Optional nodup follows from the original literal lists, not from counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

variable {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom}

/-- Removing an actual atom prefix leaves the corresponding genuine source
traversal suffix, with the same final top edge and exact dropped edge list. -/
theorem exists_suffix_of_atoms_eq_append
    (walk : M.LineTraversal incoming atom top)
    (before remaining : List M.Atom)
    (split : walk.atoms = before ++ remaining) (nonempty : remaining ≠ []) :
    ∃ (lower : M.Edge) (start : M.Atom)
        (suffix : M.LineTraversal lower start top),
      suffix.atoms = remaining ∧ suffix.edges = walk.edges.drop before.length := by
  induction before generalizing incoming atom with
  | nil =>
      exact ⟨incoming, atom, walk, by simpa using split, by simp⟩
  | cons first before ih =>
      cases walk with
      | finish serial =>
          have lengths := congrArg List.length split
          have positive := List.length_pos_iff.mpr nonempty
          simp only [atoms, List.length_append, List.length_cons, List.length_nil] at lengths
          omega
      | @step incoming bond top child parent serial parentVia rest =>
          have tailSplit : rest.atoms = before ++ remaining :=
            (List.cons.inj split).2
          rcases ih rest tailSplit with ⟨lower, start, suffix, hatoms, hedges⟩
          refine ⟨lower, start, suffix, hatoms, ?_⟩
          simpa only [edges, List.length_cons, List.drop_succ_cons] using hedges

/-- Keeping a nonempty actual atom prefix stops at its true last outgoing
edge. The incoming edge and initial atom are unchanged. -/
theorem exists_prefix_of_atoms_eq_append
    (walk : M.LineTraversal incoming atom top)
    (block after : List M.Atom)
    (split : walk.atoms = block ++ after) (nonempty : block ≠ []) :
    ∃ (upper : M.Edge) (initial : M.LineTraversal incoming atom upper),
      initial.atoms = block ∧ initial.edges = walk.edges.take (block.length + 1) := by
  induction block generalizing incoming top atom with
  | nil => exact False.elim (nonempty rfl)
  | cons first block ih =>
      cases walk with
      | @finish incoming top atom serial =>
          have firstEq : atom = first := (List.cons.inj split).1
          have tailEq : [] = block ++ after := (List.cons.inj split).2
          have blockEmpty : block = [] := (List.append_eq_nil_iff.mp tailEq.symm).1
          subst first
          subst block
          exact ⟨top, .finish serial, rfl, rfl⟩
      | @step incoming bond top child parent serial parentVia rest =>
          have firstEq : atom = first := (List.cons.inj split).1
          have tailSplit : rest.atoms = block ++ after := (List.cons.inj split).2
          subst first
          by_cases blockEmpty : block = []
          · subst block
            refine ⟨bond, .finish serial, rfl, ?_⟩
            cases rest <;> rfl
          · rcases ih rest tailSplit blockEmpty with ⟨upper, initial, hatoms, hedges⟩
            refine ⟨upper, .step serial parentVia initial, ?_, ?_⟩
            · change atom :: initial.atoms = atom :: block
              exact congrArg (List.cons atom) hatoms
            · simpa only [edges, List.length_cons, List.take_succ_cons] using
                congrArg (List.cons incoming) hedges

/-- Every literal nonempty consecutive atom block has a genuine ambient
subtraversal with its complete aligned edge slice, including both boundaries. -/
theorem exists_restriction_of_atoms_eq_append
    (walk : M.LineTraversal incoming atom top)
    (before block after : List M.Atom)
    (split : walk.atoms = before ++ block ++ after) (nonempty : block ≠ []) :
    ∃ (lower upper : M.Edge) (start : M.Atom)
        (segment : M.LineTraversal lower start upper),
      segment.atoms = block ∧
        segment.edges = (walk.edges.drop before.length).take (block.length + 1) := by
  have remainingNonempty : block ++ after ≠ [] := by
    intro empty
    exact nonempty (List.append_eq_nil_iff.mp empty).1
  rcases exists_suffix_of_atoms_eq_append walk before (block ++ after)
      (by simpa only [List.append_assoc] using split) remainingNonempty with
    ⟨lower, start, suffix, suffixAtoms, suffixEdges⟩
  rcases exists_prefix_of_atoms_eq_append suffix block after suffixAtoms nonempty with
    ⟨upper, segment, segmentAtoms, segmentEdges⟩
  refine ⟨lower, upper, start, segment, segmentAtoms, ?_⟩
  exact segmentEdges.trans (congrArg (List.take (block.length + 1)) suffixEdges)

/-- Duplicate-free original atom and edge lists give the same two nodup
certificates for the exact ambient subtraversal. -/
theorem exists_nodup_restriction_of_atoms_eq_append
    (walk : M.LineTraversal incoming atom top)
    (before block after : List M.Atom)
    (split : walk.atoms = before ++ block ++ after) (nonempty : block ≠ [])
    (edgesNodup : walk.edges.Nodup) (atomsNodup : walk.atoms.Nodup) :
    ∃ (lower upper : M.Edge) (start : M.Atom)
        (segment : M.LineTraversal lower start upper),
      segment.atoms = block ∧
        segment.edges = (walk.edges.drop before.length).take (block.length + 1) ∧
        segment.edges.Nodup ∧ segment.atoms.Nodup := by
  rcases exists_restriction_of_atoms_eq_append walk before block after split nonempty
      with ⟨lower, upper, start, segment, hatoms, hedges⟩
  refine ⟨lower, upper, start, segment, hatoms, hedges, ?_, ?_⟩
  · rw [hedges]
    exact edgesNodup.drop.take
  · rw [hatoms]
    rw [split] at atomsNodup
    exact atomsNodup.of_append_left.of_append_right

end Boltzmann.Molecule.RawIncidence.LineTraversal
