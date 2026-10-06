module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Literal components of a finite multigraph with no edges

When the ORIGINAL edge carrier is empty, connectivity is equality of
original vertices. Each existing component consequently has one vertex,
no edges, and integer circuit rank zero. A component itself supplies its
vertex representative, so no nonemptiness assumption on the whole vertex
carrier is needed.

These are generic graph facts. They do not construct a trajectory or a
reduction, identify zero-layer and positive-layer candidates, or assert
uniqueness of a molecule's layer index. Nonempty edge carriers, including
parallel edges, are outside the hypotheses and are not collapsed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

universe u v

variable {Vertex : Type u} {Edge : Type v}
    [Fintype Vertex] [Fintype Edge]
    (G : FiniteUndirectedMultigraph Vertex Edge) [IsEmpty Edge]

/-- With no original edge identities, generated connectivity is precisely
equality of the original vertices. -/
theorem sameComponent_iff_eq_of_isEmpty_edge (first second : Vertex) :
    G.SameComponent first second ↔ first = second := by
  constructor
  · intro same
    induction same with
    | rel first second adjacent =>
        obtain ⟨edge, _⟩ := adjacent
        exact isEmptyElim edge
    | refl vertex => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- Distinct original vertices remain distinct quotient components in the
empty-edge case; no vertex is replaced by a counted representative. -/
theorem componentOf_eq_iff_eq_of_isEmpty_edge (first second : Vertex) :
    G.componentOf first = G.componentOf second ↔ first = second :=
  (G.componentOf_eq_iff first second).trans
    (G.sameComponent_iff_eq_of_isEmpty_edge first second)

/-- Every existing component has exactly one original vertex, without a
global nonemptiness premise. -/
theorem card_componentVertex_of_isEmpty_edge (component : G.Component) :
    Fintype.card (G.ComponentVertex component) = 1 := by
  classical
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨Quotient.out component, Quotient.out_eq component⟩, ?_⟩
  intro vertex
  apply Subtype.ext
  exact (G.componentOf_eq_iff_eq_of_isEmpty_edge _ _).mp
    (vertex.2.trans (Quotient.out_eq component).symm)

/-- The literal component-edge subtype is empty because its original
edge carrier is empty. -/
theorem card_componentEdge_of_isEmpty_edge (component : G.Component) :
    Fintype.card (G.ComponentEdge component) = 0 := by
  letI : IsEmpty (G.ComponentEdge component) :=
    ⟨fun edge => isEmptyElim edge.1⟩
  exact Fintype.card_eq_zero

/-- Each actual component subgraph has integer circuit rank zero, using
its one vertex, zero edges, and existing one-component theorem. -/
theorem circuitRank_componentSubgraph_of_isEmpty_edge (component : G.Component) :
    (G.componentSubgraph component).circuitRank = 0 := by
  rw [circuitRank, G.card_componentEdge_of_isEmpty_edge component,
    G.card_componentVertex_of_isEmpty_edge component,
    G.card_component_componentSubgraph component]
  decide

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
