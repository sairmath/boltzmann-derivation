module

public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction
public import Mathlib.Logic.Embedding.Set

/-!
# Literal affected-component carriers for a bridge insertion

When the inserted endpoints lie in distinct original components, the
affected vertex carrier is their disjoint sum, and the affected edge
carrier is Option of their disjoint sum. None is the new bridge; each
Some keeps its original edge identity and its original component tag.
The actual local graph is isomorphic to the two component graphs with
this one bridge. Local cardinalities and rank are derived from these
carriers, not from an aggregate equality. Loops and parallel IDs survive.

This is finite-graph bookkeeping relevant to Definition 3.13 and the
Definition 4.3 cluster gate, not a governing-rule bound, a trajectory
construction, or a closed-history oracle identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- The merged component consists of exactly the two original vertex fibers. -/
theorem componentOf_insertEdge_eq_first_iff
    (G : FiniteUndirectedMultigraph Vertex Edge) (first second vertex : Vertex) :
    (G.insertEdge first second).componentOf vertex =
        (G.insertEdge first second).componentOf first ↔
      G.componentOf vertex = G.componentOf first ∨
        G.componentOf vertex = G.componentOf second := by
  change G.componentMapInsertEdge first second (G.componentOf vertex) =
    G.componentMapInsertEdge first second (G.componentOf first) ↔ _
  rw [G.componentMapInsertEdge_eq_iff]
  constructor
  · rintro (old | direct | reverse)
    · exact Or.inl old
    · exact Or.inl direct.1
    · exact Or.inr reverse.1
  · rintro (left | right)
    · exact Or.inl left
    · exact Or.inr (Or.inr ⟨right, rfl⟩)

/-- An old edge in the merged component belongs to one of the old endpoint components. -/
theorem edgeInComponent_insertEdge_some_iff
    (G : FiniteUndirectedMultigraph Vertex Edge) (first second : Vertex) (edge : Edge) :
    (G.insertEdge first second).EdgeInComponent
        ((G.insertEdge first second).componentOf first) (some edge) ↔
      G.EdgeInComponent (G.componentOf first) edge ∨
        G.EdgeInComponent (G.componentOf second) edge := by
  constructor
  · intro belongs
    have classified := (G.componentOf_insertEdge_eq_first_iff first second
      (G.edgeVertex edge)).mp (belongs _ (G.edgeVertex_mem edge))
    exact classified.imp
      ((G.edgeInComponent_iff (G.componentOf first) edge).mpr)
      ((G.edgeInComponent_iff (G.componentOf second) edge).mpr)
  · intro belongs vertex member
    exact (G.componentOf_insertEdge_eq_first_iff first second vertex).mpr
      (belongs.imp (fun h => h vertex member) (fun h => h vertex member))

/-- The affected vertex equivalence retains each literal vertex and adds
only its uniquely determined left/right original component tag. -/
def componentVertexEquivInsertEdgeOfNotSameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    (G.insertEdge first second).ComponentVertex
        ((G.insertEdge first second).componentOf first) ≃
      G.ComponentVertex (G.componentOf first) ⊕ G.ComponentVertex (G.componentOf second) := by
  classical
  refine (Equiv.subtypeEquivRight (G.componentOf_insertEdge_eq_first_iff first second)).trans
    (subtypeOrEquiv _ _ ?_)
  exact Pi.disjoint_iff.mpr fun vertex => Prop.disjoint_iff.mpr (by
    rintro ⟨left, right⟩
    exact different ((G.componentOf_eq_iff first second).mp (left.symm.trans right)))

theorem componentVertexEquivInsertEdgeOfNotSameComponent_symm_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second)
    (vertex : G.ComponentVertex (G.componentOf first) ⊕ G.ComponentVertex (G.componentOf second)) :
    ((G.componentVertexEquivInsertEdgeOfNotSameComponent different).symm vertex).1 =
      Sum.elim Subtype.val Subtype.val vertex := by
  cases vertex <;> rfl

theorem componentVertexEquivInsertEdgeOfNotSameComponent_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second)
    (vertex : (G.insertEdge first second).ComponentVertex
      ((G.insertEdge first second).componentOf first)) :
    Sum.elim Subtype.val Subtype.val
        (G.componentVertexEquivInsertEdgeOfNotSameComponent different vertex) = vertex.1 := by
  rw [← G.componentVertexEquivInsertEdgeOfNotSameComponent_symm_apply_val different,
    Equiv.symm_apply_apply]

/-- None is the actual new bridge; Some retains the original edge and tag. -/
def componentEdgeEquivInsertEdgeOfNotSameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    (G.insertEdge first second).ComponentEdge
        ((G.insertEdge first second).componentOf first) ≃
      Option (G.ComponentEdge (G.componentOf first) ⊕ G.ComponentEdge (G.componentOf second)) := by
  classical
  let split : {edge : Edge // G.EdgeInComponent (G.componentOf first) edge ∨
      G.EdgeInComponent (G.componentOf second) edge} ≃
      G.ComponentEdge (G.componentOf first) ⊕ G.ComponentEdge (G.componentOf second) :=
    subtypeOrEquiv _ _ (Pi.disjoint_iff.mpr fun edge => Prop.disjoint_iff.mpr (by
      rintro ⟨left, right⟩
      exact different ((G.componentOf_eq_iff first second).mp
        ((left _ (G.edgeVertex_mem edge)).symm.trans (right _ (G.edgeVertex_mem edge))))))
  exact {
    toFun := fun edge => match edge with
      | ⟨none, _⟩ => none
      | ⟨some old, belongs⟩ => some (split ⟨old,
          (G.edgeInComponent_insertEdge_some_iff first second old).mp belongs⟩)
    invFun := fun edge => match edge with
      | none => ⟨none, fun _ member =>
          (G.insertEdge first second).componentOf_eq_of_mem_endpoints member
            (Sym2.mem_mk_left first second)⟩
      | some old => ⟨some (split.symm old).1,
          (G.edgeInComponent_insertEdge_some_iff first second _).mpr (split.symm old).2⟩
    left_inv := by
      rintro ⟨edge, belongs⟩
      cases edge with
      | none => rfl
      | some edge =>
          apply Subtype.ext
          exact congrArg (fun e => some e.1) (split.symm_apply_apply ⟨edge, _⟩)
    right_inv := by
      intro edge
      cases edge with
      | none => rfl
      | some edge => exact congrArg some (split.apply_symm_apply edge) }

theorem componentEdgeEquivInsertEdgeOfNotSameComponent_symm_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second)
    (edge : Option (G.ComponentEdge (G.componentOf first) ⊕ G.ComponentEdge (G.componentOf second))) :
    ((G.componentEdgeEquivInsertEdgeOfNotSameComponent different).symm edge).1 =
      Option.map (Sum.elim Subtype.val Subtype.val) edge := by
  cases edge with
  | none => rfl
  | some edge => cases edge <;> rfl

/-- The newly inserted edge is literally None under the edge equivalence. -/
theorem componentEdgeEquivInsertEdgeOfNotSameComponent_apply_none
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second)
    (belongs : (G.insertEdge first second).EdgeInComponent
      ((G.insertEdge first second).componentOf first) none) :
    G.componentEdgeEquivInsertEdgeOfNotSameComponent different ⟨none, belongs⟩ = none := rfl

theorem componentEdgeEquivInsertEdgeOfNotSameComponent_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second)
    (edge : (G.insertEdge first second).ComponentEdge
      ((G.insertEdge first second).componentOf first)) :
    Option.map (Sum.elim Subtype.val Subtype.val)
        (G.componentEdgeEquivInsertEdgeOfNotSameComponent different edge) = edge.1 := by
  rw [← G.componentEdgeEquivInsertEdgeOfNotSameComponent_symm_apply_val different,
    Equiv.symm_apply_apply]

/-- The literal disjoint union of the two component graphs plus one bridge. -/
def distinctComponentBridgeGraph (G : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    FiniteUndirectedMultigraph
      (G.ComponentVertex (G.componentOf first) ⊕ G.ComponentVertex (G.componentOf second))
      (Option (G.ComponentEdge (G.componentOf first) ⊕ G.ComponentEdge (G.componentOf second))) where
  endpoints
    | none => Sym2.mk (Sum.inl ⟨first, rfl⟩) (Sum.inr ⟨second, rfl⟩)
    | some (Sum.inl edge) =>
        Sym2.map Sum.inl ((G.componentSubgraph (G.componentOf first)).endpoints edge)
    | some (Sum.inr edge) =>
        Sym2.map Sum.inr ((G.componentSubgraph (G.componentOf second)).endpoints edge)

private theorem componentSubgraph_endpoints_val
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component)
    (edge : G.ComponentEdge component) :
    Sym2.map Subtype.val ((G.componentSubgraph component).endpoints edge) = G.endpoints edge.1 := by
  change Sym2.map Subtype.val
    (Sym2.map (G.toComponentVertex component) (G.endpoints edge.1)) = _
  rw [Sym2.map_map]
  calc
    Sym2.map (fun vertex => (G.toComponentVertex component vertex).1)
        (G.endpoints edge.1) = Sym2.map id (G.endpoints edge.1) := by
      apply Sym2.map_congr
      intro vertex member
      exact congrArg Subtype.val (G.toComponentVertex_of_mem (edge.2 vertex member))
    _ = G.endpoints edge.1 := congrFun Sym2.map_id _

private theorem distinctComponentBridgeGraph_endpoints_val
    (G : FiniteUndirectedMultigraph Vertex Edge) (first second : Vertex)
    (edge : Option (G.ComponentEdge (G.componentOf first) ⊕ G.ComponentEdge (G.componentOf second))) :
    Sym2.map (Sum.elim Subtype.val Subtype.val)
        ((G.distinctComponentBridgeGraph first second).endpoints edge) =
      (G.insertEdge first second).endpoints
        (Option.map (Sum.elim Subtype.val Subtype.val) edge) := by
  cases edge with
  | none => rfl
  | some edge =>
      cases edge with
      | inl edge =>
          change Sym2.map _ (Sym2.map Sum.inl _) = G.endpoints edge.1
          rw [Sym2.map_map]
          exact componentSubgraph_endpoints_val G _ edge
      | inr edge =>
          change Sym2.map _ (Sym2.map Sum.inr _) = G.endpoints edge.1
          rw [Sym2.map_map]
          exact componentSubgraph_endpoints_val G _ edge

/-- An actual endpoint-preserving local graph isomorphism, not a rank assumption. -/
def componentSubgraphInsertEdgeIsoOfNotSameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    FiniteUndirectedMultigraphIso
      ((G.insertEdge first second).componentSubgraph
        ((G.insertEdge first second).componentOf first))
      (G.distinctComponentBridgeGraph first second) where
  vertexEquiv := G.componentVertexEquivInsertEdgeOfNotSameComponent different
  edgeEquiv := G.componentEdgeEquivInsertEdgeOfNotSameComponent different
  endpoints_map edge := by
    let forget := Sum.elim
      (Subtype.val : G.ComponentVertex (G.componentOf first) → Vertex)
      (Subtype.val : G.ComponentVertex (G.componentOf second) → Vertex)
    have injective : Function.Injective forget := by
      intro left right equal
      apply (G.componentVertexEquivInsertEdgeOfNotSameComponent different).symm.injective
      apply Subtype.ext
      simpa only [G.componentVertexEquivInsertEdgeOfNotSameComponent_symm_apply_val different]
        using equal
    apply Sym2.map.injective injective
    rw [distinctComponentBridgeGraph_endpoints_val,
      G.componentEdgeEquivInsertEdgeOfNotSameComponent_apply_val different, Sym2.map_map]
    have reader : forget ∘ G.componentVertexEquivInsertEdgeOfNotSameComponent different =
        Subtype.val := funext (G.componentVertexEquivInsertEdgeOfNotSameComponent_apply_val different)
    rw [reader, componentSubgraph_endpoints_val]

/-- Local vertex count is the sum of the two actual original component counts. -/
theorem card_componentVertex_insertEdge_of_not_sameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    Fintype.card ((G.insertEdge first second).ComponentVertex
        ((G.insertEdge first second).componentOf first)) =
      Fintype.card (G.ComponentVertex (G.componentOf first)) +
        Fintype.card (G.ComponentVertex (G.componentOf second)) :=
  (Fintype.card_congr (G.componentVertexEquivInsertEdgeOfNotSameComponent different)).trans
    Fintype.card_sum

/-- Local edge count retains both old components and adds precisely the new edge. -/
theorem card_componentEdge_insertEdge_of_not_sameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    Fintype.card ((G.insertEdge first second).ComponentEdge
        ((G.insertEdge first second).componentOf first)) =
      Fintype.card (G.ComponentEdge (G.componentOf first)) +
        Fintype.card (G.ComponentEdge (G.componentOf second)) + 1 := by
  rw [Fintype.card_congr (G.componentEdgeEquivInsertEdgeOfNotSameComponent different),
    Fintype.card_option, Fintype.card_sum]

/-- The affected local rank is the sum of the two original local ranks.
Only proved local carrier counts and the three connected-component graphs enter. -/
theorem circuitRank_componentSubgraph_insertEdge_of_not_sameComponent
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (different : ¬ G.SameComponent first second) :
    ((G.insertEdge first second).componentSubgraph
        ((G.insertEdge first second).componentOf first)).circuitRank =
      (G.componentSubgraph (G.componentOf first)).circuitRank +
        (G.componentSubgraph (G.componentOf second)).circuitRank := by
  simp only [circuitRank, card_component_componentSubgraph,
    G.card_componentEdge_insertEdge_of_not_sameComponent different,
    G.card_componentVertex_insertEdge_of_not_sameComponent different]
  push_cast
  omega

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
