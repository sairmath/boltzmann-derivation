module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph

/-!
# Extracting an actual redundant edge from positive circuit rank

The existing rooted-forest map selects literal distance-decreasing edges.
Positive rank leaves an edge outside this map. Every vertex still reaches
its original component root using selected edges, so the endpoints of that
unused edge remain connected after deleting exactly that edge identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Positive circuit rank leaves an actual edge outside the existing
distance-decreasing forest map. All component-root tags are attained. -/
theorem toy_exists_unused_edge_of_circuitRank_pos
    (G : FiniteUndirectedMultigraph Vertex Edge) (hpos : 0 < G.circuitRank) :
    ∃ edge : Edge, ∀ vertex : Vertex, G.rootedForestMap vertex ≠ Sum.inl edge := by
  classical
  have hnot : ¬ Function.Surjective G.rootedForestMap := by
    intro hsurj
    have hzero := G.circuitRank_eq_zero_iff_isForest.mpr
      ⟨G.rootedForestMap_injective, hsurj⟩
    omega
  rw [Function.Surjective] at hnot
  push Not at hnot
  obtain ⟨tag, htag⟩ := hnot
  cases tag with
  | inl edge => exact ⟨edge, htag⟩
  | inr component =>
      let root := G.componentRepresentative component
      have hcomponent : G.componentOf root = component := Quotient.out_eq component
      have hroot : root = G.vertexComponentRepresentative root := by
        change root = G.componentRepresentative (G.componentOf root)
        rw [hcomponent]
      exact False.elim (htag root ((G.rootedForestMap_of_representative root hroot).trans
        (congrArg Sum.inr hcomponent)))

variable [DecidableEq Edge]

/-- An alternative path between the endpoints of a deleted edge reroutes
every original connection. The other edge identities are retained literally. -/
theorem toy_sameComponent_after_erasing_redundant_edge
    (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge)
    (first second : Vertex) (hconnects : G.Connects edge first second)
    (hpath : (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent first second)
    {a b : Vertex} (hab : G.SameComponent a b) :
    (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent a b := by
  classical
  induction hab with
  | rel a b hab =>
      obtain ⟨other, hother⟩ := hab
      by_cases heq : other = edge
      · subst other
        rcases hother.order_eq_or_swap hconnects with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpath
        · exact Relation.EqvGen.symm _ _ hpath
      · exact Relation.EqvGen.rel _ _ ⟨⟨other, by simp [heq]⟩, hother⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Deleting an edge unused by the rooted forest leaves every vertex
connected to its same original component representative. -/
theorem toy_root_connected_after_erasing_unused_edge
    (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge)
    (hunused : ∀ vertex : Vertex, G.rootedForestMap vertex ≠ Sum.inl edge)
    (vertex : Vertex) :
    (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent vertex
      (G.vertexComponentRepresentative vertex) := by
  classical
  generalize hdist : G.simpleGraph.dist vertex (G.vertexComponentRepresentative vertex) = distance
  induction distance using Nat.strong_induction_on generalizing vertex with
  | h distance ih =>
      by_cases hroot : vertex = G.vertexComponentRepresentative vertex
      · exact hroot ▸ Relation.EqvGen.refl vertex
      · let descent := G.edgeDescent vertex hroot
        have hsame : G.SameComponent vertex descent.neighbor :=
          Relation.EqvGen.rel _ _ ⟨descent.edge, descent.connects⟩
        have hrep := G.vertexComponentRepresentative_eq_of_same hsame
        have hdecrease : G.simpleGraph.dist descent.neighbor
            (G.vertexComponentRepresentative descent.neighbor) < distance := by
          rw [← hrep, ← hdist]
          exact descent.closer
        have hnext := ih _ hdecrease descent.neighbor rfl
        have hedge : descent.edge ≠ edge := by
          intro heq
          exact hunused vertex ((G.rootedForestMap_of_nonrepresentative vertex hroot).trans
            (congrArg Sum.inl heq))
        refine Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨⟨descent.edge, by simp [hedge]⟩, descent.connects⟩) ?_
        exact hrep.symm ▸ hnext

/-- Positive circuit rank produces a literal edge and an actual alternative
endpoint connection after erasing that edge, including loops and parallel
edges. No cycle witness is assumed or extracted from equal cardinalities. -/
theorem toy_exists_erase_connected_of_circuitRank_pos
    (G : FiniteUndirectedMultigraph Vertex Edge) (hpos : 0 < G.circuitRank) :
    ∃ (edge : Edge) (first second : Vertex), G.Connects edge first second ∧
      (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent first second := by
  obtain ⟨edge, hunused⟩ := G.toy_exists_unused_edge_of_circuitRank_pos hpos
  obtain ⟨first, second, hpair⟩ := G.exists_endpoint_pair edge
  have hfirst := G.toy_root_connected_after_erasing_unused_edge edge hunused first
  have hsecond := G.toy_root_connected_after_erasing_unused_edge edge hunused second
  have hrep := G.vertexComponentRepresentative_eq_of_same
    (Relation.EqvGen.rel _ _ ⟨edge, hpair⟩)
  exact ⟨edge, first, second, hpair,
    Relation.EqvGen.trans _ _ _ hfirst (hrep.symm ▸ Relation.EqvGen.symm _ _ hsecond)⟩

/-- The same construction applied to a selected component keeps both
endpoint vertices and the deleted edge on that component's actual subtype
carriers. -/
theorem toy_component_exists_erase_connected_of_circuitRank_pos
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component)
    (hpos : 0 < (G.componentSubgraph component).circuitRank) :
    ∃ (edge : G.ComponentEdge component) (first second : G.ComponentVertex component),
      (G.componentSubgraph component).Connects edge first second ∧
      ((G.componentSubgraph component).edgeSubgraph (Finset.univ.erase edge)).SameComponent
        first second :=
  (G.componentSubgraph component).toy_exists_erase_connected_of_circuitRank_pos hpos

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
