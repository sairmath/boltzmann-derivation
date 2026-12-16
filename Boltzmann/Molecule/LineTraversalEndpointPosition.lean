module

public import Boltzmann.Molecule.LineTraversalSplice

/-!
# Endpoint positions in a nodup line traversal

This module records the two exact list-end exclusions forced by a duplicate-free
`RawIncidence.LineTraversal`: the final top edge is absent from
`edgesBeforeTop`, and the indexed incoming edge is absent from the edge-list
tail.  Direct membership and equality reformulations expose these endpoint
positions for later list-disjointness proofs.

The results are generic consequences of the registered traversal list formulas
and pointwise `List.Nodup`; they do not use cardinality arguments.  This module
does not prove splice residual disjointness, edge-fiber coverage, endpoint
well-formedness, `LinePathWellFormed`, layer or molecule packages, or any
hard-sphere equation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence.LineTraversal

/-- A traversal edge list is its indexed incoming edge followed by its
literal list tail. -/
theorem edges_eq_incoming_cons_tail
    {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    walk.edges = incoming :: walk.edges.tail := by
  cases walk <;> rfl

/-- If a traversal edge list has no duplicates, its final top edge does not
occur in the proper prefix before that top edge. -/
theorem top_not_mem_edgesBeforeTop_of_nodup
    {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup) :
    top ∉ edgesBeforeTop walk := by
  rw [edges_eq_edgesBeforeTop_append_top] at edgesNodup
  have cross := (List.nodup_append.mp edgesNodup).2.2
  intro topMem
  exact (cross top topMem top (by simp)) rfl

/-- If a traversal edge list has no duplicates, its indexed incoming edge
does not occur in the literal list tail. -/
theorem incoming_not_mem_edges_tail_of_nodup
    {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup) :
    incoming ∉ walk.edges.tail := by
  rw [edges_eq_incoming_cons_tail walk] at edgesNodup
  exact edgesNodup.notMem

/-- Under edge nodup, membership in the proper prefix is exactly full-list
membership together with inequality from the final top edge. -/
theorem mem_edgesBeforeTop_iff_mem_edges_and_ne_top
    {M : RawIncidence}
    {incoming top edge : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup) :
    edge ∈ edgesBeforeTop walk ↔ edge ∈ walk.edges ∧ edge ≠ top := by
  have topNotMem :=
    top_not_mem_edgesBeforeTop_of_nodup walk edgesNodup
  constructor
  · intro edgeMem
    refine ⟨?_, ?_⟩
    · rw [edges_eq_edgesBeforeTop_append_top]
      simp [edgeMem]
    · intro edgeEqual
      subst edge
      exact topNotMem edgeMem
  · rintro ⟨edgeMem, edgeNe⟩
    rw [edges_eq_edgesBeforeTop_append_top] at edgeMem
    simp only [List.mem_append, List.mem_singleton] at edgeMem
    exact edgeMem.resolve_right edgeNe

/-- Under edge nodup, membership in the literal tail is exactly full-list
membership together with inequality from the indexed incoming edge. -/
theorem mem_edges_tail_iff_mem_edges_and_ne_incoming
    {M : RawIncidence}
    {incoming top edge : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup) :
    edge ∈ walk.edges.tail ↔ edge ∈ walk.edges ∧ edge ≠ incoming := by
  have incomingNotMem :=
    incoming_not_mem_edges_tail_of_nodup walk edgesNodup
  constructor
  · intro edgeMem
    refine ⟨?_, ?_⟩
    · rw [edges_eq_incoming_cons_tail walk]
      simp [edgeMem]
    · intro edgeEqual
      subst edge
      exact incomingNotMem edgeMem
  · rintro ⟨edgeMem, edgeNe⟩
    rw [edges_eq_incoming_cons_tail walk] at edgeMem
    simp only [List.mem_cons] at edgeMem
    exact edgeMem.resolve_left edgeNe

/-- For an edge known to occur in a nodup traversal, equality with the final
top edge is equivalent to absence from the proper prefix. -/
theorem eq_top_iff_not_mem_edgesBeforeTop_of_mem
    {M : RawIncidence}
    {incoming top edge : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup)
    (edgeMem : edge ∈ walk.edges) :
    edge = top ↔ edge ∉ edgesBeforeTop walk := by
  constructor
  · rintro rfl
    exact top_not_mem_edgesBeforeTop_of_nodup walk edgesNodup
  · intro edgeNotMem
    by_contra edgeNe
    exact edgeNotMem
      ((mem_edgesBeforeTop_iff_mem_edges_and_ne_top
        walk edgesNodup).2 ⟨edgeMem, edgeNe⟩)

/-- For an edge known to occur in a nodup traversal, equality with the
indexed incoming edge is equivalent to absence from the literal tail. -/
theorem eq_incoming_iff_not_mem_edges_tail_of_mem
    {M : RawIncidence}
    {incoming top edge : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (edgesNodup : walk.edges.Nodup)
    (edgeMem : edge ∈ walk.edges) :
    edge = incoming ↔ edge ∉ walk.edges.tail := by
  constructor
  · rintro rfl
    exact incoming_not_mem_edges_tail_of_nodup walk edgesNodup
  · intro edgeNotMem
    by_contra edgeNe
    exact edgeNotMem
      ((mem_edges_tail_iff_mem_edges_and_ne_incoming
        walk edgesNodup).2 ⟨edgeMem, edgeNe⟩)

end RawIncidence.LineTraversal

end Boltzmann.Molecule
