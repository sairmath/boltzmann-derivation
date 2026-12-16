module

public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Isomorphisms of finite undirected multigraphs

The graph constructions in the paper frequently use different finite
identity carriers for the same literal multigraph.  This file records the
appropriate carrier-exact notion of isomorphism: equivalences on vertices
and edge identities whose endpoint maps commute.  Parallel edges and loops
are therefore preserved rather than collapsed.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

universe u v u' v'

/-- A carrier-exact isomorphism of finite undirected multigraphs. -/
structure FiniteUndirectedMultigraphIso
    {Vertex : Type u} {Edge : Type v}
    {Vertex' : Type u'} {Edge' : Type v'}
    [Fintype Vertex] [Fintype Edge]
    [Fintype Vertex'] [Fintype Edge']
    (source : FiniteUndirectedMultigraph Vertex Edge)
    (target : FiniteUndirectedMultigraph Vertex' Edge') where
  vertexEquiv : Vertex ≃ Vertex'
  edgeEquiv : Edge ≃ Edge'
  endpoints_map : ∀ edge,
    target.endpoints (edgeEquiv edge) =
      Sym2.map vertexEquiv (source.endpoints edge)

namespace FiniteUndirectedMultigraphIso

variable {Vertex : Type u} {Edge : Type v}
  {Vertex' : Type u'} {Edge' : Type v'}
  [Fintype Vertex] [Fintype Edge]
  [Fintype Vertex'] [Fintype Edge']
  {source : FiniteUndirectedMultigraph Vertex Edge}
  {target : FiniteUndirectedMultigraph Vertex' Edge'}

noncomputable section

/-- Identity isomorphism. -/
def refl (graph : FiniteUndirectedMultigraph Vertex Edge) :
    FiniteUndirectedMultigraphIso graph graph where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  endpoints_map := by
    intro edge
    simp

/-- Reverse a multigraph isomorphism. -/
def symm (iso : FiniteUndirectedMultigraphIso source target) :
    FiniteUndirectedMultigraphIso target source where
  vertexEquiv := iso.vertexEquiv.symm
  edgeEquiv := iso.edgeEquiv.symm
  endpoints_map := by
    intro edge
    have hmap := iso.endpoints_map (iso.edgeEquiv.symm edge)
    rw [iso.edgeEquiv.apply_symm_apply] at hmap
    apply Sym2.map.injective iso.vertexEquiv.injective
    simpa [Sym2.map_map] using hmap.symm

/-- Compose carrier-exact multigraph isomorphisms. -/
def trans
    {Vertex'' : Type*} {Edge'' : Type*}
    [Fintype Vertex''] [Fintype Edge'']
    {third : FiniteUndirectedMultigraph Vertex'' Edge''}
    (first : FiniteUndirectedMultigraphIso source target)
    (second : FiniteUndirectedMultigraphIso target third) :
    FiniteUndirectedMultigraphIso source third where
  vertexEquiv := first.vertexEquiv.trans second.vertexEquiv
  edgeEquiv := first.edgeEquiv.trans second.edgeEquiv
  endpoints_map := by
    intro edge
    change third.endpoints (second.edgeEquiv (first.edgeEquiv edge)) =
      Sym2.map (fun vertex =>
        second.vertexEquiv (first.vertexEquiv vertex))
        (source.endpoints edge)
    rw [second.endpoints_map, first.endpoints_map]
    simp [Sym2.map_map]

/-- Endpoint incidence is preserved and reflected. -/
theorem connects_iff
    (iso : FiniteUndirectedMultigraphIso source target)
    (edge : Edge) (first second : Vertex) :
    target.Connects (iso.edgeEquiv edge)
        (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.Connects edge first second := by
  constructor
  · intro hconnects
    apply Sym2.map.injective iso.vertexEquiv.injective
    rw [← iso.endpoints_map edge]
    simpa [FiniteUndirectedMultigraph.Connects] using hconnects
  · intro hconnects
    rw [FiniteUndirectedMultigraph.Connects, iso.endpoints_map edge,
      hconnects]
    simp

/-- Adjacency is preserved and reflected by the vertex equivalence. -/
theorem adjacent_iff
    (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    target.Adjacent (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.Adjacent first second := by
  constructor
  · rintro ⟨targetEdge, htarget⟩
    let sourceEdge := iso.edgeEquiv.symm targetEdge
    refine ⟨sourceEdge, (iso.connects_iff sourceEdge first second).mp ?_⟩
    simpa [sourceEdge] using htarget
  · rintro ⟨sourceEdge, hsource⟩
    exact ⟨iso.edgeEquiv sourceEdge,
      (iso.connects_iff sourceEdge first second).2 hsource⟩

/-- Mapping vertices through an isomorphism preserves connectedness. -/
theorem sameComponent_map
    (iso : FiniteUndirectedMultigraphIso source target)
    {first second : Vertex} (hsame : source.SameComponent first second) :
    target.SameComponent (iso.vertexEquiv first) (iso.vertexEquiv second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((iso.adjacent_iff first second).2 hadjacent)
  | refl vertex => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Pulling vertices back through an isomorphism preserves connectedness. -/
theorem sameComponent_symm_map
    (iso : FiniteUndirectedMultigraphIso source target)
    {first second : Vertex'} (hsame : target.SameComponent first second) :
    source.SameComponent (iso.vertexEquiv.symm first)
      (iso.vertexEquiv.symm second) := by
  induction hsame with
  | rel first second hadjacent =>
      apply Relation.EqvGen.rel _ _
      apply (iso.adjacent_iff
        (iso.vertexEquiv.symm first) (iso.vertexEquiv.symm second)).mp
      simpa using hadjacent
  | refl vertex => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Connectedness is invariant under the vertex equivalence. -/
theorem sameComponent_iff
    (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    target.SameComponent (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.SameComponent first second := by
  constructor
  · intro hsame
    simpa using iso.sameComponent_symm_map hsame
  · exact iso.sameComponent_map

/-- Isomorphic multigraphs have canonically equivalent connected-component
carriers. -/
def componentEquiv
    (iso : FiniteUndirectedMultigraphIso source target) :
    source.Component ≃ target.Component where
  toFun := Quotient.map iso.vertexEquiv fun _ _ hsame =>
    iso.sameComponent_map hsame
  invFun := Quotient.map iso.vertexEquiv.symm fun _ _ hsame =>
    iso.sameComponent_symm_map hsame
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    change Quotient.mk _ (iso.vertexEquiv.symm (iso.vertexEquiv vertex)) =
      Quotient.mk _ vertex
    rw [iso.vertexEquiv.symm_apply_apply]
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    change Quotient.mk _ (iso.vertexEquiv (iso.vertexEquiv.symm vertex)) =
      Quotient.mk _ vertex
    rw [iso.vertexEquiv.apply_symm_apply]

@[simp]
theorem componentEquiv_componentOf
    (iso : FiniteUndirectedMultigraphIso source target)
    (vertex : Vertex) :
    iso.componentEquiv (source.componentOf vertex) =
      target.componentOf (iso.vertexEquiv vertex) :=
  rfl

/-- The literal vertex fibers of corresponding connected components are
canonically equivalent. -/
def componentVertexEquiv
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    {vertex : Vertex // vertex ∈ source.componentVertices component} ≃
      {vertex : Vertex' //
        vertex ∈ target.componentVertices (iso.componentEquiv component)} where
  toFun vertex := ⟨iso.vertexEquiv vertex.1, by
    rw [target.mem_componentVertices_iff,
      ← iso.componentEquiv_componentOf]
    exact congrArg iso.componentEquiv
      ((source.mem_componentVertices_iff component vertex.1).mp vertex.2)⟩
  invFun vertex := ⟨iso.vertexEquiv.symm vertex.1, by
    rw [source.mem_componentVertices_iff]
    apply iso.componentEquiv.injective
    rw [iso.componentEquiv_componentOf,
      iso.vertexEquiv.apply_symm_apply]
    exact (target.mem_componentVertices_iff
      (iso.componentEquiv component) vertex.1).mp vertex.2⟩
  left_inv vertex := by
    apply Subtype.ext
    exact iso.vertexEquiv.symm_apply_apply vertex.1
  right_inv vertex := by
    apply Subtype.ext
    exact iso.vertexEquiv.apply_symm_apply vertex.1

/-- Corresponding connected components have exactly the same number of
literal vertices. -/
theorem componentVertices_card_eq
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    (source.componentVertices component).card =
      (target.componentVertices (iso.componentEquiv component)).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (iso.componentVertexEquiv component)

/-- Circuit rank is invariant under a carrier-exact multigraph
isomorphism. -/
theorem circuitRank_eq
    (iso : FiniteUndirectedMultigraphIso source target) :
    source.circuitRank = target.circuitRank := by
  unfold FiniteUndirectedMultigraph.circuitRank
  rw [Fintype.card_congr iso.edgeEquiv,
    Fintype.card_congr iso.vertexEquiv,
    Fintype.card_congr iso.componentEquiv]

/-- The literal edge-identity forest predicate is invariant under multigraph
isomorphism. -/
theorem isForest_iff
    (iso : FiniteUndirectedMultigraphIso source target) :
    source.IsForest ↔ target.IsForest := by
  rw [← source.circuitRank_eq_zero_iff_isForest,
    ← target.circuitRank_eq_zero_iff_isForest, iso.circuitRank_eq]

end

end FiniteUndirectedMultigraphIso

end Boltzmann.Combinatorics
