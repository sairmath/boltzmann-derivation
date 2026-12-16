module

public import Boltzmann.Estimates.Prop129ActualLineGraphConnections
public import Boltzmann.Combinatorics.MultigraphUnaffectedComponentInsertion

/-!
# One literal collision edge can destroy at most two single roots

Use the line/collision graph: its vertices are actual particle lines and
its edges are actual atom identities. A single root meets no other root,
no initially marked line and no cycle in its component. Adding a literal
edge affects only its two old endpoint components, each of which contains
at most one single root. Component rank away from those endpoints is
preserved by an existing carrier-exact component graph isomorphism.

This proves the numerical add-back step with constant two in the correct
edge-deletion model. Original/actual molecular source alternatives and
their cycle readers remain separate consumers; no final exception count
is an input to this graph theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Combinatorics

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Actual marked roots with none of the three connection alternatives.
Cycles use the circuit rank of this root's actual component subgraph. -/
noncomputable def q129GraphSingleRoots (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) : Finset Vertex :=
  roots.filter fun root =>
    (∀ other ∈ roots, G.SameComponent root other → other = root) ∧
    (∀ linked ∈ initial, ¬ G.SameComponent root linked) ∧
    ¬ (0 : ℤ) < (G.componentSubgraph (G.componentOf root)).circuitRank

/-- Every old component contains at most one of these single roots. -/
theorem q129_graph_single_root_fiber_card (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (vertex : Vertex) :
    ((q129GraphSingleRoots G roots initial).filter fun root => G.componentOf root = G.componentOf vertex).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro first firstMember second secondMember
  obtain ⟨firstSingle, firstOwner⟩ := Finset.mem_filter.mp firstMember
  obtain ⟨secondSingle, secondOwner⟩ := Finset.mem_filter.mp secondMember
  have only := (Finset.mem_filter.mp firstSingle).2.1
  have secondRoot := (Finset.mem_filter.mp secondSingle).1
  exact (only second secondRoot ((G.componentOf_eq_iff first second).mp
    (firstOwner.trans secondOwner.symm))).symm

/-- A root lost from the single set by adding one edge must lie in one
of its two OLD endpoint components. The other component predicates,
including actual component circuit rank, are unchanged. -/
theorem q129_graph_single_root_insert_affected (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (first second root : Vertex)
    (single : root ∈ q129GraphSingleRoots G roots initial)
    (lost : root ∉ q129GraphSingleRoots (G.insertEdge first second) roots initial) :
    G.componentOf root = G.componentOf first ∨ G.componentOf root = G.componentOf second := by
  by_contra unaffected
  have awayFirst : G.componentOf root ≠ G.componentOf first := fun same => unaffected (Or.inl same)
  have awaySecond : G.componentOf root ≠ G.componentOf second := fun same => unaffected (Or.inr same)
  have reflect (other : Vertex) (connected : (G.insertEdge first second).SameComponent root other) :
      G.SameComponent root other := by
    rcases (G.sameComponent_insertEdge_iff first second root other).mp connected with old | viaFirst | viaSecond
    · exact old
    · exact False.elim (awayFirst ((G.componentOf_eq_iff root first).mpr viaFirst.1))
    · exact False.elim (awaySecond ((G.componentOf_eq_iff root second).mpr viaSecond.1))
  obtain ⟨rooted, noOther, noInitial, noCycle⟩ := Finset.mem_filter.mp single
  apply lost
  apply Finset.mem_filter.mpr
  refine ⟨rooted, (fun other member joined => noOther other member (reflect other joined)),
    (fun linked member joined => noInitial linked member (reflect linked joined)), ?_⟩
  rwa [G.circuitRank_componentSubgraph_insertEdge_of_unaffected awayFirst awaySecond]

/-- The literal add-back step has the printed constant two: at most one
single root in each old endpoint component can lose its single status. -/
theorem q129_graph_single_root_insert_bound (G : FiniteUndirectedMultigraph Vertex Edge)
    (roots initial : Finset Vertex) (first second : Vertex) :
    (q129GraphSingleRoots G roots initial).card ≤
      (q129GraphSingleRoots (G.insertEdge first second) roots initial).card + 2 := by
  let old := q129GraphSingleRoots G roots initial
  let updated := q129GraphSingleRoots (G.insertEdge first second) roots initial
  let firstFiber := old.filter (fun root => G.componentOf root = G.componentOf first)
  let secondFiber := old.filter (fun root => G.componentOf root = G.componentOf second)
  have affected : old \ updated ⊆ firstFiber ∪ secondFiber := by
    intro root member
    obtain ⟨single, lost⟩ := Finset.mem_sdiff.mp member
    rcases q129_graph_single_root_insert_affected G roots initial first second root single lost with atFirst | atSecond
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨single, atFirst⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨single, atSecond⟩)
  have bound := (Finset.card_le_card affected).trans (Finset.card_union_le firstFiber secondFiber)
  have firstBound := q129_graph_single_root_fiber_card G roots initial first
  have secondBound := q129_graph_single_root_fiber_card G roots initial second
  have partition := Finset.card_sdiff_add_card_inter old updated
  have shared := Finset.card_le_card (Finset.inter_subset_right (s₁ := old) (s₂ := updated))
  change old.card ≤ updated.card + 2
  change firstFiber.card ≤ 1 at firstBound
  change secondFiber.card ≤ 1 at secondBound
  omega

end Boltzmann.HardSphere
