module

public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Forest paths for the full ov-boundary

The graph argument keeps atom vertices and maximal-segment vertices separate.
A family of connected, pairwise edge-disjoint subgraphs of a forest has an
acyclic atom--segment incidence graph.  In particular, a path that avoids one
segment cannot reconnect two distinct atoms of that segment.  Actual serial
paths and current-state component identifications are supplied in OvBoundary.

The source forest below is the literal induced bond multigraph forest of a
layer.  Passing to its simple graph is only a proved consequence of that
source premise.  No forest assumption on the whole UD state, no all-C
assumption, and no detached-incidence identification is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

attribute [local instance] Classical.propDecidable

/-- The bipartite graph remembers an atom and a segment as different kinds
of vertices, including an intermediate O-atom incident to a segment. -/
def proposition1218IncidenceGraph {V I : Type*} (support : I → Set V) :
    SimpleGraph (V ⊕ I) where
  Adj x y := match x, y with
    | .inl a, .inr i => a ∈ support i
    | .inr i, .inl a => a ∈ support i
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- At an atom vertex the represented atom is fixed; at a segment vertex
it may be any atom on that segment. -/
def proposition1218IncidenceRep {V I : Type*} (support : I → Set V)
    (vertex : V ⊕ I) (a : V) : Prop :=
  match vertex with
  | .inl b => a = b
  | .inr i => a ∈ support i

/-- Edges of a different segment survive deletion of one segment's edges. -/
theorem p1218_part_le_delete_other {V I : Type*}
    (G : SimpleGraph V) (parts : I → SimpleGraph V)
    (part_le : ∀ i, parts i ≤ G)
    (edge_disjoint : ∀ i j, i ≠ j → Disjoint (parts i).edgeSet (parts j).edgeSet)
    {i j : I} (different : i ≠ j) :
    parts i ≤ G.deleteEdges (parts j).edgeSet := by
  intro x y hxy
  refine SimpleGraph.deleteEdges_adj.mpr ⟨part_le i hxy, ?_⟩
  exact Set.disjoint_left.mp (edge_disjoint i j different) hxy

/-- An incidence walk avoiding a given segment expands to a bond walk that
uses no edge of that segment.  Each expansion stays in its displayed graph;
there is no assertion that an entire maximal segment lies in a layer. -/
theorem p1218_incidenceWalk_reachable {V I : Type*}
    (G : SimpleGraph V) (parts : I → SimpleGraph V) (support : I → Set V)
    (part_le : ∀ i, parts i ≤ G)
    (edge_disjoint : ∀ i j, i ≠ j → Disjoint (parts i).edgeSet (parts j).edgeSet)
    (connected : ∀ i {x y}, x ∈ support i → y ∈ support i → (parts i).Reachable x y)
    (excluded : I) {u v : V ⊕ I}
    (walk : (proposition1218IncidenceGraph support).Walk u v)
    (avoids : Sum.inr excluded ∉ walk.support)
    {x y : V} (hx : proposition1218IncidenceRep support u x)
    (hy : proposition1218IncidenceRep support v y) :
    (G.deleteEdges (parts excluded).edgeSet).Reachable x y := by
  have segmentReach {i : I} (different : i ≠ excluded) {a b : V}
      (ha : a ∈ support i) (hb : b ∈ support i) :
      (G.deleteEdges (parts excluded).edgeSet).Reachable a b :=
    (connected i ha hb).mono
      (p1218_part_le_delete_other G parts part_le edge_disjoint different)
  induction walk generalizing x y with
  | @nil vertex =>
      cases vertex with
      | inl a =>
          change x = a at hx
          change y = a at hy
          subst x
          subst y
          exact .refl _
      | inr i =>
          exact segmentReach (fun h => avoids (by simp [h])) hx hy
  | @cons u v w adjacent tail ih =>
      have avoidsTail : Sum.inr excluded ∉ tail.support :=
        fun h => avoids (List.mem_cons_of_mem _ h)
      cases u with
      | inl a =>
          cases v with
          | inl b => exact False.elim adjacent
          | inr i =>
              change x = a at hx
              subst x
              exact ih avoidsTail adjacent hy
      | inr i =>
          cases v with
          | inr j => exact False.elim adjacent
          | inl a =>
              have different : i ≠ excluded := fun h => avoids (by simp [h])
              exact (segmentReach different hx adjacent).trans
                (ih avoidsTail rfl hy)

/-- In a forest, a path using only one subgraph and a path using none of
its edges can have the same endpoints only when those endpoints coincide. -/
theorem p1218_forest_disjoint_reachable_eq {V : Type*} {G H : SimpleGraph V}
    (forest : G.IsAcyclic) (subset : H ≤ G) {a b : V}
    (inside : H.Reachable a b) (outside : (G.deleteEdges H.edgeSet).Reachable a b) :
    a = b := by
  classical
  obtain ⟨p, hp⟩ := inside.exists_isPath
  obtain ⟨q, hq⟩ := outside.exists_isPath
  have kept : G.deleteEdges H.edgeSet ≤ G := by
    intro x y adjacent
    exact (SimpleGraph.deleteEdges_adj.mp adjacent).1
  have same := congrArg Subtype.val
    ((forest.subsingleton_path _ _).elim ⟨p.mapLe subset, hp.mapLe subset⟩ ⟨q.mapLe kept, hq.mapLe kept⟩)
  have sameEdges := congrArg SimpleGraph.Walk.edges same
  simp only [SimpleGraph.Walk.edges_mapLe_eq_edges] at sameEdges
  cases p with
  | nil => rfl
  | @cons _ w _ edge rest =>
      exfalso
      have member : s(a, w) ∈ q.edges := by
        rw [← sameEdges]
        simp
      have adj := q.adj_of_mem_edges member
      exact (SimpleGraph.deleteEdges_adj.mp adj).2 edge


/-- A hypothetical incidence cycle based at a segment supplies two
edge-disjoint routes between its distinct adjacent atom vertices. -/
theorem p1218_incidence_no_cycle_at_label {V I : Type*}
    (G : SimpleGraph V) (parts : I → SimpleGraph V) (support : I → Set V)
    (hforest : G.IsAcyclic)
    (part_le : ∀ i, parts i ≤ G)
    (edge_disjoint : ∀ i j, i ≠ j → Disjoint (parts i).edgeSet (parts j).edgeSet)
    (connected : ∀ i {x y}, x ∈ support i → y ∈ support i → (parts i).Reachable x y)
    {i : I} (cycle : (proposition1218IncidenceGraph support).Walk (.inr i) (.inr i)) :
    ¬ cycle.IsCycle := by
  intro cyclic
  cases cycle with
  | nil => exact cyclic.ne_nil rfl
  | @cons _ next _ adjacent tail =>
      cases next with
      | inr j => exact adjacent
      | inl x =>
          have tailPath := (SimpleGraph.Walk.cons_isCycle_iff tail adjacent).mp cyclic |>.1
          have tailNotNil := SimpleGraph.Walk.not_nil_of_isCycle_cons cyclic
          have lastAdjacent := tail.adj_penultimate tailNotNil
          have avoids : Sum.inr i ∉ tail.dropLast.support := by
            apply ((SimpleGraph.Walk.isPath_concat lastAdjacent).mp ?_).2
            simpa only [SimpleGraph.Walk.concat_dropLast] using tailPath
          cases last : tail.penultimate with
          | inr j =>
              rw [last] at lastAdjacent
              exact lastAdjacent
          | inl y =>
              have hy : y ∈ support i := by
                rw [last] at lastAdjacent
                exact lastAdjacent
              have outside : (G.deleteEdges (parts i).edgeSet).Reachable x y :=
                p1218_incidenceWalk_reachable G parts support part_le edge_disjoint
                  connected i tail.dropLast avoids rfl (by rw [last]; rfl)
              have same : x = y := p1218_forest_disjoint_reachable_eq hforest
                (part_le i) (connected i adjacent hy) outside
              apply cyclic.snd_ne_penultimate
              rw [SimpleGraph.Walk.snd_cons,
                SimpleGraph.Walk.penultimate_cons_of_not_nil adjacent tail tailNotNil,
                last, same]

/-- Connected edge-disjoint segment subgraphs of a forest have an acyclic
atom--segment incidence graph.  Singleton segment supports are permitted. -/
theorem p1218_incidenceGraph_isAcyclic {V I : Type*}
    (G : SimpleGraph V) (parts : I → SimpleGraph V) (support : I → Set V)
    (hforest : G.IsAcyclic)
    (part_le : ∀ i, parts i ≤ G)
    (edge_disjoint : ∀ i j, i ≠ j → Disjoint (parts i).edgeSet (parts j).edgeSet)
    (connected : ∀ i {x y}, x ∈ support i → y ∈ support i → (parts i).Reachable x y) :
    (proposition1218IncidenceGraph support).IsAcyclic := by
  intro start cycle cyclic
  cases start with
  | inr i =>
      exact p1218_incidence_no_cycle_at_label G parts support hforest part_le
        edge_disjoint connected cycle cyclic
  | inl a =>
      have adjacent := cycle.adj_snd cyclic.not_nil
      cases second : cycle.snd with
      | inl b =>
          rw [second] at adjacent
          exact adjacent
      | inr i =>
          have member : Sum.inr i ∈ cycle.support := by
            rw [← second]
            exact List.mem_of_mem_tail (cycle.snd_mem_tail_support cyclic.not_nil)
          exact p1218_incidence_no_cycle_at_label G parts support hforest part_le
            edge_disjoint connected (cycle.rotate (.inr i) member) (cyclic.rotate member)

/-- In a forest, two edges from a connected removed set to one connected
part of its complement have identical endpoints on both sides. -/
theorem p1218_forest_crossing_unique {V : Type*}
    (G : SimpleGraph V) (forest : G.IsAcyclic) (cut : Set V)
    {x y i j : V} (hx : x ∉ cut) (hy : y ∉ cut)
    (hi : i ∈ cut) (hj : j ∈ cut)
    (outside : (G.induce cutᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (inside : (G.induce cut).Reachable ⟨i, hi⟩ ⟨j, hj⟩)
    (hxi : G.Adj x i) (hyj : G.Adj y j) : x = y ∧ i = j := by
  classical
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp forest hxi
  have sameEdge : s(y, j) = s(x, i) := by
    by_contra different
    let deleted := G.deleteEdges {s(x, i)}
    let insideMap : G.induce cut →g deleted :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b adjacent
          refine SimpleGraph.deleteEdges_adj.mpr ⟨adjacent, ?_⟩
          simp only [Set.mem_singleton_iff]
          intro equal
          rcases Sym2.eq_iff.mp equal with equal | swapped
          · exact hx (equal.1 ▸ a.2)
          · exact hx (swapped.2 ▸ b.2) }
    let outsideMap : G.induce cutᶜ →g deleted :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b adjacent
          refine SimpleGraph.deleteEdges_adj.mpr ⟨adjacent, ?_⟩
          simp only [Set.mem_singleton_iff]
          intro equal
          rcases Sym2.eq_iff.mp equal with equal | swapped
          · exact b.2 (equal.2.symm ▸ hi)
          · exact a.2 (swapped.1.symm ▸ hi) }
    have outsidePath : deleted.Reachable x y := outside.map outsideMap
    have insidePath : deleted.Reachable i j := inside.map insideMap
    have otherEdge : deleted.Adj y j := SimpleGraph.deleteEdges_adj.mpr
      ⟨hyj, by simpa only [Set.mem_singleton_iff] using different⟩
    exact bridge (outsidePath.trans (otherEdge.reachable.trans insidePath.symm))
  rcases Sym2.eq_iff.mp sameEdge with same | swapped
  · exact ⟨same.1.symm, same.2.symm⟩
  · exact False.elim (hx (swapped.2 ▸ hj))

end Boltzmann.Combinatorics

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

theorem p1218_simpleGraph_acyclic_of_ranked
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (certificate : graph.RankedForestCertificate) :
    graph.simpleGraph.IsAcyclic := by
  classical
  intro start cycle hcycle
  have support : cycle.support.toFinset.Nonempty := by
    refine ⟨start, ?_⟩
    simp
  obtain ⟨highest, member, maximal⟩ :=
    cycle.support.toFinset.exists_max_image certificate.rank support
  have inSupport : highest ∈ cycle.support := by simpa using member
  let rotated := cycle.rotate highest inSupport
  have cyclic : rotated.IsCycle := hcycle.rotate inSupport
  have nonempty : ¬ rotated.Nil := cyclic.not_nil
  have firstAdjacent : graph.simpleGraph.Adj highest rotated.snd := rotated.adj_snd nonempty
  have lastAdjacent : graph.simpleGraph.Adj rotated.penultimate highest :=
    rotated.adj_penultimate nonempty
  obtain ⟨_, firstEdge, firstConnects⟩ :=
    (graph.simpleGraph_adj highest rotated.snd).mp firstAdjacent
  obtain ⟨_, lastEdge, lastConnects⟩ :=
    (graph.simpleGraph_adj rotated.penultimate highest).mp lastAdjacent
  have secondSupport : rotated.snd ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_tail (rotated.snd_mem_tail_support nonempty)
  have lastSupport : rotated.penultimate ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_dropLast (rotated.penultimate_mem_dropLast_support nonempty)
  have secondMax : certificate.rank rotated.snd ≤ certificate.rank highest :=
    maximal _ (by simpa using secondSupport)
  have lastMax : certificate.rank rotated.penultimate ≤ certificate.rank highest :=
    maximal _ (by simpa using lastSupport)
  have firstChild : certificate.edgeChild firstEdge = highest := by
    rcases firstConnects.order_eq_or_swap (certificate.connects firstEdge) with same | swapped
    · have smaller := certificate.rank_decreases firstEdge
      rw [← same.1, ← same.2] at smaller
      exact False.elim ((not_lt_of_ge secondMax) smaller)
    · exact swapped.1.symm
  have lastChild : certificate.edgeChild lastEdge = highest := by
    rcases lastConnects.order_eq_or_swap (certificate.connects lastEdge) with same | swapped
    · exact same.2.symm
    · have smaller := certificate.rank_decreases lastEdge
      rw [← swapped.2, ← swapped.1] at smaller
      exact False.elim ((not_lt_of_ge lastMax) smaller)
  have sameEdge : firstEdge = lastEdge :=
    certificate.edgeChild_injective (firstChild.trans lastChild.symm)
  have endpoints : Sym2.mk highest rotated.snd = Sym2.mk rotated.penultimate highest :=
    firstConnects.symm.trans (sameEdge ▸ lastConnects)
  rcases Sym2.eq_iff.mp endpoints with same | swapped
  · exact lastAdjacent.ne same.1.symm
  · exact cyclic.snd_ne_penultimate swapped.2

/-- The source layer's edge-identity-preserving forest supplies the simple
forest used for path uniqueness. -/
theorem p1218_bondSimpleGraph_isAcyclic_of_isForestIn (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (L : Finset M.Atom)
    (hforest : M.IsForestIn hbond L) :
    (M.bondSimpleGraph L).IsAcyclic := by
  let graph := M.inducedBondMultigraph hbond L
  have forest : graph.IsForest := by
    apply graph.circuitRank_eq_zero_iff_isForest.mp
    rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
    exact hforest
  have same : graph.simpleGraph = M.bondSimpleGraph L := by
    ext a b
    simp only [graph, FiniteUndirectedMultigraph.simpleGraph_adj,
      M.inducedBondMultigraph_adjacent_iff, M.bondSimpleGraph_adj]
  rw [← same]
  exact p1218_simpleGraph_acyclic_of_ranked graph
    (graph.rankedForestCertificateOfForest forest)

end Boltzmann.Molecule.RawIncidence
