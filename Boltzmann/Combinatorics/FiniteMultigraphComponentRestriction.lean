import Mathlib.Algebra.BigOperators.Ring.Finset
import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Circuit rank is additive over connected components

A finite multigraph splits into its connected components, and each component
carries a subgraph: the vertices of that component and the edges whose
endpoints lie in it.  Every edge belongs to exactly one component, because the
endpoints of an edge are connected to each other by that very edge.

Each component subgraph is connected, so its circuit rank is
`#edges - #vertices + 1`.  Summing over components recovers
`#edges - #vertices + #components`, which is the circuit rank of the whole
graph.

This is the arithmetic behind any divide-and-conquer bound on the circuit rank:
a bound proved component by component adds up to a bound on the whole.
-/

namespace Boltzmann.Combinatorics

namespace FiniteUndirectedMultigraph

universe u v

variable {Vertex : Type u} {Edge : Type v}
  [Fintype Vertex] [Fintype Edge]

noncomputable section

/-- Endpoints presented as an ordered pair. -/
theorem exists_endpoint_pair (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : Edge) : ∃ first second : Vertex,
      G.endpoints edge = Sym2.mk first second := by
  generalize G.endpoints edge = z
  induction z using Sym2.ind with
  | _ first second => exact ⟨first, second, rfl⟩

/-- Endpoints of one edge lie in one component. -/
theorem componentOf_eq_of_mem_endpoints
    (G : FiniteUndirectedMultigraph Vertex Edge) {edge : Edge}
    {first second : Vertex} (hfirst : first ∈ G.endpoints edge)
    (hsecond : second ∈ G.endpoints edge) :
    G.componentOf first = G.componentOf second := by
  obtain ⟨a, b, hab⟩ := G.exists_endpoint_pair edge
  rw [hab, Sym2.mem_iff] at hfirst hsecond
  have hadj : G.Adjacent a b := ⟨edge, hab⟩
  have hab' : G.componentOf a = G.componentOf b :=
    (G.componentOf_eq_iff a b).mpr (Relation.EqvGen.rel _ _ hadj)
  rcases hfirst with rfl | rfl <;> rcases hsecond with rfl | rfl
  · rfl
  · exact hab'
  · exact hab'.symm
  · rfl

/-- An edge belongs to a component when both its endpoints do. -/
def EdgeInComponent (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) (edge : Edge) : Prop :=
  ∀ vertex ∈ G.endpoints edge, G.componentOf vertex = component

/-- The vertex carrier of one component. -/
abbrev ComponentVertex (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) :=
  {vertex : Vertex // G.componentOf vertex = component}

/-- The edge carrier of one component. -/
abbrev ComponentEdge (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) :=
  {edge : Edge // G.EdgeInComponent component edge}

instance componentVertexFintype (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) : Fintype (G.ComponentVertex component) :=
  Fintype.ofFinite _

instance componentEdgeFintype (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) : Fintype (G.ComponentEdge component) :=
  Fintype.ofFinite _

/-- A total retraction onto one component, used only to transport endpoint
pairs; it is the identity on the component itself. -/
def toComponentVertex (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) (vertex : Vertex) :
    G.ComponentVertex component := by
  classical
  exact if h : G.componentOf vertex = component then ⟨vertex, h⟩
    else ⟨Quotient.out component, Quotient.out_eq component⟩

@[simp] theorem toComponentVertex_of_mem
    (G : FiniteUndirectedMultigraph Vertex Edge) {component : G.Component}
    {vertex : Vertex} (h : G.componentOf vertex = component) :
    G.toComponentVertex component vertex = ⟨vertex, h⟩ := by
  classical
  simp [toComponentVertex, h]

/-- **The subgraph carried by one connected component.** -/
def componentSubgraph (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) :
    FiniteUndirectedMultigraph (G.ComponentVertex component)
      (G.ComponentEdge component) where
  endpoints := fun edge =>
    Sym2.map (G.toComponentVertex component) (G.endpoints edge.1)

/-- A chosen endpoint of an edge. -/
def edgeVertex (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge) :
    Vertex :=
  Classical.choose (G.exists_endpoint_pair edge)

theorem edgeVertex_mem (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : Edge) : G.edgeVertex edge ∈ G.endpoints edge := by
  obtain ⟨second, hpair⟩ := Classical.choose_spec (G.exists_endpoint_pair edge)
  show Classical.choose (G.exists_endpoint_pair edge) ∈ G.endpoints edge
  have hmem : Classical.choose (G.exists_endpoint_pair edge) ∈
      Sym2.mk (Classical.choose (G.exists_endpoint_pair edge)) second :=
    Sym2.mem_mk_left _ _
  rwa [← hpair] at hmem

/-- The component containing an edge, read off one of its endpoints. -/
def edgeComponent (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge) :
    G.Component :=
  G.componentOf (G.edgeVertex edge)

theorem edgeInComponent_iff (G : FiniteUndirectedMultigraph Vertex Edge)
    (component : G.Component) (edge : Edge) :
    G.EdgeInComponent component edge ↔ G.edgeComponent edge = component := by
  have hmem := G.edgeVertex_mem edge
  constructor
  · intro h
    exact h _ hmem
  · intro h vertex hvertex
    rw [← h, edgeComponent]
    exact G.componentOf_eq_of_mem_endpoints hvertex hmem

theorem sum_card_componentVertex (G : FiniteUndirectedMultigraph Vertex Edge) :
    (∑ component : G.Component,
        Fintype.card (G.ComponentVertex component)) = Fintype.card Vertex := by
  classical
  symm
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun vertex => G.componentOf vertex)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun component _ => ?_
  rw [Fintype.card_subtype]

theorem sum_card_componentEdge (G : FiniteUndirectedMultigraph Vertex Edge) :
    (∑ component : G.Component,
        Fintype.card (G.ComponentEdge component)) = Fintype.card Edge := by
  classical
  symm
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun edge => G.edgeComponent edge)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun component _ => ?_
  rw [Fintype.card_subtype]
  exact Finset.card_nbij id (fun _ h => by
      simpa [G.edgeInComponent_iff component] using h)
    (fun _ _ _ _ h => h)
    (fun edge h => ⟨edge, by simpa [G.edgeInComponent_iff component] using h, rfl⟩)

/-- **Each component subgraph is connected.** -/
theorem sameComponent_componentSubgraph
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component)
    (u v : G.ComponentVertex component) :
    (G.componentSubgraph component).SameComponent u v := by
  classical
  have hsame : G.SameComponent u.1 v.1 :=
    (G.componentOf_eq_iff u.1 v.1).mp (u.2.trans v.2.symm)
  have key : ∀ x y : Vertex, G.SameComponent x y →
      ∀ (hx : G.componentOf x = component) (hy : G.componentOf y = component),
        (G.componentSubgraph component).SameComponent ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hadj =>
        intro hx hy
        obtain ⟨edge, hedge⟩ := hadj
        have hin : G.EdgeInComponent component edge := by
          intro w hw
          rw [hedge, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact hx
          · exact hy
        refine Relation.EqvGen.rel _ _ ⟨⟨edge, hin⟩, ?_⟩
        show Sym2.map (G.toComponentVertex component) (G.endpoints edge) =
          Sym2.mk _ _
        rw [hedge, Sym2.map_mk, G.toComponentVertex_of_mem hx,
          G.toComponentVertex_of_mem hy]
    | refl x =>
        intro hx hy
        exact Relation.EqvGen.refl _
    | symm x y _ ih =>
        intro hy hx
        exact Relation.EqvGen.symm _ _ (ih hx hy)
    | trans x y z hxy _ ih₁ ih₂ =>
        intro hx hz
        have hy : G.componentOf y = component := by
          rw [← (G.componentOf_eq_iff x y).mpr hxy]
          exact hx
        exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)
  exact key u.1 v.1 hsame u.2 v.2

/-- A component subgraph has exactly one component. -/
theorem card_component_componentSubgraph
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component) :
    Fintype.card (G.componentSubgraph component).Component = 1 := by
  classical
  refine Fintype.card_eq_one_iff.mpr
    ⟨(G.componentSubgraph component).componentOf
      ⟨Quotient.out component, Quotient.out_eq component⟩, ?_⟩
  intro y
  induction y using Quotient.ind with
  | _ w =>
      exact ((G.componentSubgraph component).componentOf_eq_iff w _).mpr
        (G.sameComponent_componentSubgraph component w _)

/-- **Circuit rank is additive over connected components.** -/
theorem sum_circuitRank_componentSubgraph
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    (∑ component : G.Component,
        (G.componentSubgraph component).circuitRank) = G.circuitRank := by
  classical
  have hE : (∑ component : G.Component,
      (Fintype.card (G.ComponentEdge component) : ℤ)) =
      (Fintype.card Edge : ℤ) := by
    exact_mod_cast G.sum_card_componentEdge
  have hV : (∑ component : G.Component,
      (Fintype.card (G.ComponentVertex component) : ℤ)) =
      (Fintype.card Vertex : ℤ) := by
    exact_mod_cast G.sum_card_componentVertex
  simp only [circuitRank, G.card_component_componentSubgraph]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hE, hV, Finset.sum_const,
    Finset.card_univ]
  simp

/-! ## Dropping edges -/

/-- The subgraph keeping every vertex and a chosen set of edge identities. -/
def edgeSubgraph (G : FiniteUndirectedMultigraph Vertex Edge)
    (kept : Finset Edge) :
    FiniteUndirectedMultigraph Vertex {edge : Edge // edge ∈ kept} where
  endpoints := fun edge => G.endpoints edge.1

theorem sameComponent_of_edgeSubgraph
    (G : FiniteUndirectedMultigraph Vertex Edge) (kept : Finset Edge)
    {u v : Vertex} (h : (G.edgeSubgraph kept).SameComponent u v) :
    G.SameComponent u v := by
  induction h with
  | rel x y hadj =>
      obtain ⟨edge, hedge⟩ := hadj
      exact Relation.EqvGen.rel _ _ ⟨edge.1, hedge⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Dropping edges cannot decrease the number of components.** -/
theorem card_component_le_of_edgeSubgraph
    (G : FiniteUndirectedMultigraph Vertex Edge) (kept : Finset Edge) :
    Fintype.card G.Component ≤
      Fintype.card (G.edgeSubgraph kept).Component := by
  classical
  refine Fintype.card_le_of_surjective
    (fun component => G.componentOf (Quotient.out component)) ?_
  intro component
  refine ⟨(G.edgeSubgraph kept).componentOf (Quotient.out component), ?_⟩
  have hsub : (G.edgeSubgraph kept).SameComponent
      (Quotient.out ((G.edgeSubgraph kept).componentOf
        (Quotient.out component))) (Quotient.out component) :=
    ((G.edgeSubgraph kept).componentOf_eq_iff _ _).mp (Quotient.out_eq _)
  have hG := G.sameComponent_of_edgeSubgraph kept hsub
  show G.componentOf (Quotient.out ((G.edgeSubgraph kept).componentOf
    (Quotient.out component))) = component
  rw [(G.componentOf_eq_iff _ _).mpr hG]
  exact Quotient.out_eq component

/-- **The circuit rank grows by at most the number of dropped edges.**

Removing an edge either closes a cycle or splits a component, so a rank bound
for a subgraph gives a rank bound for the whole up to the count of what was
removed. -/
theorem circuitRank_le_edgeSubgraph_add
    (G : FiniteUndirectedMultigraph Vertex Edge) (kept : Finset Edge) :
    G.circuitRank ≤ (G.edgeSubgraph kept).circuitRank +
      ((Fintype.card Edge : ℤ) - (kept.card : ℤ)) := by
  classical
  have hcomponent : (Fintype.card G.Component : ℤ) ≤
      (Fintype.card (G.edgeSubgraph kept).Component : ℤ) := by
    exact_mod_cast G.card_component_le_of_edgeSubgraph kept
  have hcard : Fintype.card {edge : Edge // edge ∈ kept} = kept.card :=
    Fintype.card_coe kept
  simp only [circuitRank, hcard]
  omega

end

end FiniteUndirectedMultigraph

end Boltzmann.Combinatorics
