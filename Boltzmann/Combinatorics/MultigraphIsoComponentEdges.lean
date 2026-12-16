module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Actual edge identities in corresponding multigraph components

This is the componentwise carrier restriction of a genuine finite
multigraph isomorphism. Membership retains the existing universal condition
that EVERY endpoint belongs to the stated component. The equivalence uses
the original edge map, so loops and parallel edge identities remain intact.
Isolated vertex components have empty edge carriers without a special case.

These generic readers permit actual collision-event isomorphisms to
transport component event counts. They do not identify a collision graph
component with a molecule component or equate any recollision ranks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso

noncomputable section

variable {Vertex Edge Vertex' Edge' : Type*}
  [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
  {source : FiniteUndirectedMultigraph Vertex Edge}
  {target : FiniteUndirectedMultigraph Vertex' Edge'}

/-- The original edge map preserves and reflects the literal condition
that all endpoints belong to the corresponding component. -/
theorem edgeInComponent_map_iff
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) (edge : Edge) :
    target.EdgeInComponent (iso.componentEquiv component) (iso.edgeEquiv edge) ↔
      source.EdgeInComponent component edge := by
  constructor
  · intro belongs vertex member
    apply iso.componentEquiv.injective
    rw [iso.componentEquiv_componentOf]
    apply belongs (iso.vertexEquiv vertex)
    rw [iso.endpoints_map]
    exact Sym2.mem_map.mpr ⟨vertex, member, rfl⟩
  · intro belongs vertex member
    rw [iso.endpoints_map] at member
    obtain ⟨original, originalMember, rfl⟩ := Sym2.mem_map.mp member
    exact (iso.componentEquiv_componentOf original).symm.trans
      (congrArg iso.componentEquiv (belongs original originalMember))

/-- The genuine component-edge subtypes are equivalent by restricting
the SAME edge equivalence, not by choosing equal-cardinality carriers. -/
def componentEdgeEquiv
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    source.ComponentEdge component ≃
      target.ComponentEdge (iso.componentEquiv component) :=
  Equiv.subtypeEquiv iso.edgeEquiv
    (fun edge => (iso.edgeInComponent_map_iff component edge).symm)

/-- The forward reader retains the original isomorphism's edge identity. -/
theorem componentEdgeEquiv_apply_val
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) (edge : source.ComponentEdge component) :
    (iso.componentEdgeEquiv component edge).1 = iso.edgeEquiv edge.1 := rfl

/-- The inverse reader likewise retains the original inverse edge map. -/
theorem componentEdgeEquiv_symm_apply_val
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component)
    (edge : target.ComponentEdge (iso.componentEquiv component)) :
    ((iso.componentEdgeEquiv component).symm edge).1 =
      iso.edgeEquiv.symm edge.1 := rfl

/-- Corresponding components have equal counts of literal edge identities,
including parallel edges and loops. -/
theorem componentEdge_card_eq
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    Fintype.card (source.ComponentEdge component) =
      Fintype.card (target.ComponentEdge (iso.componentEquiv component)) :=
  Fintype.card_congr (iso.componentEdgeEquiv component)

/-- The existing chosen-endpoint component reader is natural because
membership was proved for ALL endpoints, not because choices are aligned. -/
theorem edgeComponent_map
    (iso : FiniteUndirectedMultigraphIso source target) (edge : Edge) :
    target.edgeComponent (iso.edgeEquiv edge) =
      iso.componentEquiv (source.edgeComponent edge) := by
  apply (target.edgeInComponent_iff _ _).mp
  apply (iso.edgeInComponent_map_iff (source.edgeComponent edge) edge).mpr
  exact (source.edgeInComponent_iff _ _).mpr rfl

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
