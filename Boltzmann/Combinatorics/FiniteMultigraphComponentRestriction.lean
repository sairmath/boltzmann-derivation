module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Boltzmann.Combinatorics.FiniteMultigraph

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

@[expose] public section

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

/-! ## Dropping vertices -/

/-- The edges surviving the deletion of a vertex set. -/
abbrev KeptEdge (G : FiniteUndirectedMultigraph Vertex Edge)
    (removed : Finset Vertex) :=
  {edge : Edge // ∀ w ∈ G.endpoints edge, w ∉ removed}

/-- The vertices surviving the deletion of a vertex set. -/
abbrev KeptVertex {Vertex : Type u} (removed : Finset Vertex) :=
  {vertex : Vertex // vertex ∉ removed}

instance keptEdgeFintype (G : FiniteUndirectedMultigraph Vertex Edge)
    (removed : Finset Vertex) : Fintype (G.KeptEdge removed) :=
  Fintype.ofFinite _

instance keptVertexFintype (removed : Finset Vertex) :
    Fintype (KeptVertex removed) :=
  Fintype.ofFinite _

/-- A retraction onto the surviving vertices, chosen relative to a surviving
edge so that it exists even when everything else is deleted.  It is the
identity on the surviving vertices. -/
def toKeptVertex (G : FiniteUndirectedMultigraph Vertex Edge)
    {removed : Finset Vertex} (edge : G.KeptEdge removed) (vertex : Vertex) :
    KeptVertex removed := by
  classical
  exact if h : vertex ∉ removed then ⟨vertex, h⟩
    else ⟨G.edgeVertex edge.1, edge.2 _ (G.edgeVertex_mem edge.1)⟩

@[simp] theorem toKeptVertex_of_notMem
    (G : FiniteUndirectedMultigraph Vertex Edge) {removed : Finset Vertex}
    (edge : G.KeptEdge removed) {vertex : Vertex} (h : vertex ∉ removed) :
    G.toKeptVertex edge vertex = ⟨vertex, h⟩ := by
  classical
  simp [toKeptVertex, h]

/-- **The induced subgraph left by deleting a vertex set.** -/
def vertexDeletion (G : FiniteUndirectedMultigraph Vertex Edge)
    (removed : Finset Vertex) :
    FiniteUndirectedMultigraph (KeptVertex removed) (G.KeptEdge removed) where
  endpoints := fun edge => Sym2.map (G.toKeptVertex edge) (G.endpoints edge.1)

theorem sameComponent_of_vertexDeletion
    (G : FiniteUndirectedMultigraph Vertex Edge) (removed : Finset Vertex)
    {u v : KeptVertex removed}
    (h : (G.vertexDeletion removed).SameComponent u v) :
    G.SameComponent u.1 v.1 := by
  induction h with
  | rel x y hadj =>
      obtain ⟨edge, hedge⟩ := hadj
      obtain ⟨a, b, hab⟩ := G.exists_endpoint_pair edge.1
      have ha : a ∉ removed := edge.2 a (by rw [hab]; exact Sym2.mem_mk_left _ _)
      have hb : b ∉ removed := edge.2 b (by rw [hab]; exact Sym2.mem_mk_right _ _)
      have hmapped : Sym2.mk (⟨a, ha⟩ : KeptVertex removed) ⟨b, hb⟩ =
          Sym2.mk x y := by
        rw [← hedge]
        show _ = Sym2.map (G.toKeptVertex edge) (G.endpoints edge.1)
        rw [hab, Sym2.map_mk, G.toKeptVertex_of_notMem edge ha,
          G.toKeptVertex_of_notMem edge hb]
      rcases Sym2.eq_iff.mp hmapped with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Relation.EqvGen.rel _ _ ⟨edge.1, ?_⟩
        show G.endpoints edge.1 = Sym2.mk x.1 y.1
        rw [hab, ← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
      · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨edge.1, ?_⟩)
        show G.endpoints edge.1 = Sym2.mk y.1 x.1
        rw [hab, ← congrArg Subtype.val h1, ← congrArg Subtype.val h2]
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Deleting vertices costs at most one component apiece.** -/
theorem card_component_le_of_vertexDeletion
    (G : FiniteUndirectedMultigraph Vertex Edge) (removed : Finset Vertex) :
    Fintype.card G.Component ≤
      Fintype.card (G.vertexDeletion removed).Component + removed.card := by
  classical
  have hsurj : Function.Surjective
      (fun x : (G.vertexDeletion removed).Component ⊕
          {vertex : Vertex // vertex ∈ removed} =>
        match x with
        | .inl component => G.componentOf (Quotient.out component).1
        | .inr vertex => G.componentOf vertex.1) := by
    intro component
    by_cases hmem : Quotient.out component ∈ removed
    · exact ⟨.inr ⟨Quotient.out component, hmem⟩, Quotient.out_eq component⟩
    · refine ⟨.inl ((G.vertexDeletion removed).componentOf
        ⟨Quotient.out component, hmem⟩), ?_⟩
      have hsub := G.sameComponent_of_vertexDeletion removed
        (((G.vertexDeletion removed).componentOf_eq_iff _ _).mp
          (Quotient.out_eq ((G.vertexDeletion removed).componentOf
            ⟨Quotient.out component, hmem⟩)))
      show G.componentOf (Quotient.out ((G.vertexDeletion removed).componentOf
        ⟨Quotient.out component, hmem⟩)).1 = component
      rw [(G.componentOf_eq_iff _ _).mpr hsub]
      exact Quotient.out_eq component
  have hle := Fintype.card_le_of_surjective _ hsurj
  rwa [Fintype.card_sum, Fintype.card_coe] at hle

/-- **The circuit rank grows by at most the number of edges lost.** -/
theorem circuitRank_le_vertexDeletion_add
    (G : FiniteUndirectedMultigraph Vertex Edge) (removed : Finset Vertex) :
    G.circuitRank ≤ (G.vertexDeletion removed).circuitRank +
      ((Fintype.card Edge : ℤ) -
        (Fintype.card (G.KeptEdge removed) : ℤ)) := by
  classical
  have hcomponent : (Fintype.card G.Component : ℤ) ≤
      (Fintype.card (G.vertexDeletion removed).Component : ℤ) +
        (removed.card : ℤ) := by
    exact_mod_cast G.card_component_le_of_vertexDeletion removed
  have hvertex : removed.card + Fintype.card (KeptVertex removed) =
      Fintype.card Vertex := by
    have hfilter : (Finset.univ.filter fun vertex : Vertex => vertex ∉ removed)
        = removedᶜ := by
      ext vertex
      simp
    rw [Fintype.card_subtype, hfilter, Finset.card_compl]
    have hle := Finset.card_le_univ removed
    omega
  have hvertexInt : (removed.card : ℤ) +
      (Fintype.card (KeptVertex removed) : ℤ) = (Fintype.card Vertex : ℤ) := by
    exact_mod_cast hvertex
  simp only [circuitRank]
  omega

/-- Components are no more numerous than vertices. -/
theorem card_component_le_card_vertex
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    Fintype.card G.Component ≤ Fintype.card Vertex :=
  Fintype.card_le_of_surjective (fun vertex => G.componentOf vertex)
    (fun component => ⟨Quotient.out component, Quotient.out_eq component⟩)

/-- **The circuit rank never exceeds the edge count.** -/
theorem circuitRank_le_card_edge (G : FiniteUndirectedMultigraph Vertex Edge) :
    G.circuitRank ≤ (Fintype.card Edge : ℤ) := by
  have hle : (Fintype.card G.Component : ℤ) ≤ (Fintype.card Vertex : ℤ) := by
    exact_mod_cast G.card_component_le_card_vertex
  simp only [circuitRank]
  omega

/-! ## The handshake count -/

/-- The vertices incident to one edge. -/
def incidentVertices (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : Edge) : Finset Vertex := by
  classical
  exact Finset.univ.filter fun vertex => vertex ∈ G.endpoints edge

/-- The edges incident to one vertex. -/
def incidentEdges (G : FiniteUndirectedMultigraph Vertex Edge)
    (vertex : Vertex) : Finset Edge := by
  classical
  exact Finset.univ.filter fun edge => vertex ∈ G.endpoints edge

/-- A non-loop edge has exactly two incident vertices. -/
theorem card_incidentVertices (G : FiniteUndirectedMultigraph Vertex Edge)
    {edge : Edge} (hloop : ¬ (G.endpoints edge).IsDiag) :
    (G.incidentVertices edge).card = 2 := by
  classical
  obtain ⟨first, second, hpair⟩ := G.exists_endpoint_pair edge
  have hne : first ≠ second := by
    intro hEq
    exact hloop (by rw [hpair, hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hset : G.incidentVertices edge = {first, second} := by
    ext vertex
    simp only [incidentVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      hpair, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hset, Finset.card_pair hne]

/-- **The handshake count.**

In a multigraph without loops the incidences number twice the edges. -/
theorem sum_card_incidentEdges (G : FiniteUndirectedMultigraph Vertex Edge)
    (hloop : ∀ edge : Edge, ¬ (G.endpoints edge).IsDiag) :
    (∑ vertex : Vertex, (G.incidentEdges vertex).card) =
      2 * Fintype.card Edge := by
  classical
  have hleft : ∀ vertex : Vertex, (G.incidentEdges vertex).card =
      ∑ edge : Edge, if vertex ∈ G.endpoints edge then 1 else 0 := by
    intro vertex
    rw [Finset.sum_boole]
    rfl
  have hright : ∀ edge : Edge, (G.incidentVertices edge).card =
      ∑ vertex : Vertex, if vertex ∈ G.endpoints edge then 1 else 0 := by
    intro edge
    rw [Finset.sum_boole]
    rfl
  rw [Finset.sum_congr rfl fun vertex _ => hleft vertex, Finset.sum_comm]
  rw [← Finset.sum_congr rfl fun edge _ => hright edge]
  rw [Finset.sum_congr rfl fun edge _ => G.card_incidentVertices (hloop edge),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

end

end FiniteUndirectedMultigraph

end Boltzmann.Combinatorics
