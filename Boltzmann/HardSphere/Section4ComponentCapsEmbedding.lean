module

public import Boltzmann.HardSphere.Section4ActualCapAgreement

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph
open Classical Boltzmann.HardSphere
noncomputable section

private theorem caps_of_iso
    {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    {source : FiniteUndirectedMultigraph V E} {target : FiniteUndirectedMultigraph W F}
    (iso : FiniteUndirectedMultigraphIso source target) {Lambda Gamma : ℕ}
    (caps : target.Section4ComponentCaps Lambda Gamma) :
    source.Section4ComponentCaps Lambda Gamma := by
  intro vertex
  have bound := caps (iso.vertexEquiv vertex)
  have size := Fintype.card_congr (iso.componentSubgraphVertexEquiv (source.componentOf vertex))
  have rank := iso.componentSubgraph_circuitRank_eq (source.componentOf vertex)
  rw [iso.componentEquiv_componentOf] at size rank
  exact ⟨size ▸ bound.1, rank ▸ bound.2⟩

private def subgraphInsertIso
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : FiniteUndirectedMultigraph V E) (kept : Finset E)
    (edge : E) (fresh : edge ∉ kept) (first second : V)
    (endpoints : graph.endpoints edge = Sym2.mk first second) :
    FiniteUndirectedMultigraphIso ((graph.edgeSubgraph kept).insertEdge first second)
      (graph.edgeSubgraph (insert edge kept)) where
  vertexEquiv := Equiv.refl V
  edgeEquiv := (Finset.subtypeInsertEquivOption fresh).symm
  endpoints_map := by
    intro old
    cases old with
    | none => simpa [edgeSubgraph, insertEdge, Finset.subtypeInsertEquivOption] using endpoints
    | some old => simp [edgeSubgraph, insertEdge, Finset.subtypeInsertEquivOption]

/-- Literal edge deletion preserves both component caps, including parallel
edges and isolated vertices. The proof removes actual edges one at a time
using the exact component insertion identities. -/
theorem section4ComponentCaps_edgeSubgraph
    {V E : Type*} [Fintype V] [Fintype E]
    (graph : FiniteUndirectedMultigraph V E) {Lambda Gamma : ℕ}
    (caps : graph.Section4ComponentCaps Lambda Gamma) (kept : Finset E) :
    (graph.edgeSubgraph kept).Section4ComponentCaps Lambda Gamma := by
  have prune (extra : Finset E) :
      (graph.edgeSubgraph (kept ∪ extra)).Section4ComponentCaps Lambda Gamma →
        (graph.edgeSubgraph kept).Section4ComponentCaps Lambda Gamma := by
    induction extra using Finset.induction_on with
    | empty =>
        intro bound
        rw [Finset.union_empty] at bound
        exact bound
    | @insert edge extra fresh induction =>
        intro bound
        by_cases retained : edge ∈ kept
        · have sets : kept ∪ insert edge extra = kept ∪ extra := by
            ext other
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (member | rfl | member)
              · exact Or.inl member
              · exact Or.inl retained
              · exact Or.inr member
            · exact fun member => member.elim Or.inl (fun member => Or.inr (Or.inr member))
          rw [sets] at bound
          exact induction bound
        · have absent : edge ∉ kept ∪ extra := by simpa only [Finset.mem_union, not_or] using ⟨retained, fresh⟩
          obtain ⟨first, second, endpoints⟩ := graph.exists_endpoint_pair edge
          have inserted : (graph.edgeSubgraph (insert edge (kept ∪ extra))).Section4ComponentCaps Lambda Gamma := by
            have sets : kept ∪ insert edge extra = insert edge (kept ∪ extra) := by
              ext other
              simp only [Finset.mem_union, Finset.mem_insert]
              tauto
            rw [sets] at bound
            exact bound
          have after := caps_of_iso (subgraphInsertIso graph (kept ∪ extra) edge absent first second endpoints) inserted
          exact induction (section4ComponentCaps_of_insert _ Lambda Gamma first second after)
  apply prune Finset.univ
  have allIso : FiniteUndirectedMultigraphIso (graph.edgeSubgraph (kept ∪ Finset.univ)) graph :=
    { vertexEquiv := Equiv.refl V
      edgeEquiv :=
        { toFun := Subtype.val
          invFun := fun edge => ⟨edge, Finset.mem_union_right _ (Finset.mem_univ edge)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      endpoints_map := fun _ => by simp [edgeSubgraph] }
  exact caps_of_iso allIso caps

/-- A spanning carrier-exact multigraph embedding inherits the original
component particle and circuit-rank caps. All physical vertices are kept;
only distinct edge identities may be omitted. -/
theorem section4ComponentCaps_of_embedding
    {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (source : FiniteUndirectedMultigraph V E) (target : FiniteUndirectedMultigraph W F)
    (vertices : V ≃ W) (edges : E ↪ F)
    (endpoints : ∀ edge, target.endpoints (edges edge) = Sym2.map vertices (source.endpoints edge))
    {Lambda Gamma : ℕ} (caps : target.Section4ComponentCaps Lambda Gamma) :
    source.Section4ComponentCaps Lambda Gamma := by
  let kept : Finset F := Finset.univ.image edges
  let edgeMap : E → {edge : F // edge ∈ kept} := fun edge =>
    ⟨edges edge, Finset.mem_image.mpr ⟨edge, Finset.mem_univ edge, rfl⟩⟩
  have injective : Function.Injective edgeMap := fun _ _ equal =>
    edges.injective (congrArg Subtype.val equal)
  have surjective : Function.Surjective edgeMap := by
    intro edge
    obtain ⟨original, _, equal⟩ := Finset.mem_image.mp edge.2
    exact ⟨original, Subtype.ext equal⟩
  let iso : FiniteUndirectedMultigraphIso source (target.edgeSubgraph kept) :=
    { vertexEquiv := vertices
      edgeEquiv := Equiv.ofBijective edgeMap ⟨injective, surjective⟩
      endpoints_map := endpoints }
  exact caps_of_iso iso (section4ComponentCaps_edgeSubgraph target caps kept)

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
