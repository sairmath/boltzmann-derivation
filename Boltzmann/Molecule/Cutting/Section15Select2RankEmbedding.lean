module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Section 15: circuit-rank comparison along actual graph embeddings

Locked source: arXiv:2408.07818v3, the circuit-rank argument in the proof of
Proposition 15.8, page 183. This helper permits a target with additional
vertices and additional literal edges. It contracts source components and
counts the complement edge carrier; neither simplicity nor preservation
of ambient connected components is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Injective vertex and edge maps preserving actual endpoint pairs cannot
decrease circuit rank. The edge map must itself be injective, so parallel
bond identities are never silently collapsed. -/
theorem section15_circuitRank_le_of_embeddings
    {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    (source : FiniteUndirectedMultigraph V E)
    (target : FiniteUndirectedMultigraph V' E')
    (vertices : V ↪ V') (edges : E ↪ E')
    (endpoints : ∀ e, target.endpoints (edges e) =
      Sym2.map vertices (source.endpoints e)) :
    source.circuitRank ≤ target.circuitRank := by
  let Outside := {v : V' // v ∉ Set.range vertices}
  let ContractedVertex := source.Component ⊕ Outside
  let project : V' → ContractedVertex := fun v =>
    if hv : v ∈ Set.range vertices then
      Sum.inl (source.componentOf (Classical.choose hv))
    else Sum.inr ⟨v, hv⟩
  have project_image (v : V) : project (vertices v) = Sum.inl (source.componentOf v) := by
    have hv : vertices v ∈ Set.range vertices := ⟨v, rfl⟩
    simp only [project, dite_eq_left hv]
    exact congrArg (fun w => Sum.inl (source.componentOf w))
      (vertices.injective (Classical.choose_spec hv))
  have project_surjective : Function.Surjective project := by
    intro v
    rcases v with c | v
    · refine ⟨vertices (Quotient.out c), ?_⟩
      rw [project_image]
      exact congrArg Sum.inl (Quotient.out_eq c)
    · refine ⟨v.1, ?_⟩
      simp only [project, dite_eq_right v.2]
      rfl
  let Dropped := {e : E' // e ∉ Set.range edges}
  let graph : FiniteUndirectedMultigraph ContractedVertex Dropped := {
    endpoints := fun e => Sym2.map project (target.endpoints e.1) }
  have mappedAdjacent : ∀ x y : V', target.Adjacent x y →
      graph.SameComponent (project x) (project y) := by
    rintro x y ⟨e, he⟩
    by_cases old : e ∈ Set.range edges
    · obtain ⟨se, rfl⟩ := old
      obtain ⟨u, v, huv⟩ := source.exists_endpoint_pair se
      have hmapped : Sym2.mk (vertices u) (vertices v) = Sym2.mk x y := by
        rw [← he, endpoints se, huv, Sym2.map_mk]
      have comp : source.componentOf u = source.componentOf v :=
        (source.componentOf_eq_iff u v).mpr (Relation.EqvGen.rel _ _ ⟨se, huv⟩)
      have eq : project (vertices u) = project (vertices v) := by
        rw [project_image, project_image, comp]
      rcases Sym2.eq_iff.mp hmapped with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have eq' : project x = project y := hu ▸ hv ▸ eq
        rw [eq']
        exact Relation.EqvGen.refl _
      · have eq' : project y = project x := hu ▸ hv ▸ eq
        rw [eq']
        exact Relation.EqvGen.refl _
    · apply Relation.EqvGen.rel
      refine ⟨⟨e, old⟩, ?_⟩
      change Sym2.map project (target.endpoints e) = Sym2.mk (project x) (project y)
      rw [he, Sym2.map_mk]
  have mappedSame : ∀ x y : V', target.SameComponent x y →
      graph.SameComponent (project x) (project y) := by
    intro x y same
    induction same with
    | rel x y adjacent => exact mappedAdjacent x y adjacent
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let componentMap : target.Component → graph.Component := Quotient.map project mappedSame
  have surjective : Function.Surjective componentMap := by
    intro c
    obtain ⟨v, hv⟩ := project_surjective (Quotient.out c)
    refine ⟨target.componentOf v, ?_⟩
    change graph.componentOf (project v) = c
    rw [hv]
    exact Quotient.out_eq c
  have componentBound := Fintype.card_le_of_surjective componentMap surjective
  have contractionBound := graph.card_vertex_le_card_edge_add_card_component
  have total : Fintype.card source.Component + Fintype.card Outside ≤
      Fintype.card Dropped + Fintype.card target.Component := by
    simpa only [ContractedVertex, Fintype.card_sum] using
      contractionBound.trans (Nat.add_le_add_left componentBound _)
  have outside : Fintype.card Outside + Fintype.card V = Fintype.card V' := by
    have bound := Fintype.card_le_of_injective vertices vertices.injective
    simp only [Outside, Fintype.card_subtype_compl, Fintype.card_range]
    omega
  have dropped : Fintype.card Dropped + Fintype.card E = Fintype.card E' := by
    have bound := Fintype.card_le_of_injective edges edges.injective
    simp only [Dropped, Fintype.card_subtype_compl, Fintype.card_range]
    omega
  have totalInt : (Fintype.card source.Component : ℤ) + Fintype.card Outside ≤
      Fintype.card Dropped + Fintype.card target.Component := by exact_mod_cast total
  have outsideInt : (Fintype.card Outside : ℤ) + Fintype.card V =
      Fintype.card V' := by exact_mod_cast outside
  have droppedInt : (Fintype.card Dropped : ℤ) + Fintype.card E =
      Fintype.card E' := by exact_mod_cast dropped
  unfold circuitRank
  omega

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
