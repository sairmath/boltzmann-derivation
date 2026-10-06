module

public import Boltzmann.Molecule.Section10.InitialLinkPathProduct
public import Boltzmann.Molecule.Section10.InitialLinkForestDeletion
public import Boltzmann.Molecule.Section10.InitialLinkCloseComponent

/-!
# The pointwise replacement majorant for one original initial-link tree

Source: Proposition 10.1, printed page 96. This module actually deletes
the original far-branch edges, counts the resulting close components,
derives their geometric diameter bound and constructs the consecutive
component-sorted path. The final inequality compares the genuine original
edge product and the new unordered-pair product, with arbitrary explicit
boundary conventions on both sides. No normalization oracle is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

variable {V E X : Type*} [Fintype V] [Fintype E] [PseudoMetricSpace X]

def initialLinkCloseEdgeSet (graph : FiniteUndirectedMultigraph V E)
    (position : V → X) (oldBoundary : E → InitialLinkBoundaryConvention)
    (epsilon : ℝ) : Finset E :=
  Finset.univ.filter (fun edge => InitialLinkRetainedClose (oldBoundary edge) epsilon
    (initialLinkPairDistance position (graph.endpoints edge)))

theorem initialLinkCloseEdgeSet_adjacent_distance
    (graph : FiniteUndirectedMultigraph V E)
    (position : V → X) (oldBoundary : E → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (first second : V)
    (adjacent : (graph.edgeSubgraph
      (initialLinkCloseEdgeSet graph position oldBoundary epsilon)).simpleGraph.Adj first second) :
    dist (position first) (position second) ≤ epsilon := by
  obtain ⟨_distinct, edge, endpoints⟩ :=
    (FiniteUndirectedMultigraph.simpleGraph_adj _ first second).mp adjacent
  have retained := (Finset.mem_filter.mp edge.2).2
  have bound := initialLinkRetainedClose_le retained
  change graph.endpoints edge.1 = Sym2.mk first second at endpoints
  simpa only [endpoints, initialLinkPairDistance, Sym2.lift_mk] using bound

/-- The actual Proposition 10.1 path construction and product majorant for
one original tree, including every explicit original and new boundary
choice. The order is constructed by its actual close components. -/
theorem exists_initialLinkTree_majorant
    (graph : FiniteUndirectedMultigraph V E) (forest : graph.IsForest)
    (oneComponent : Fintype.card graph.Component = 1)
    (large : 2 ≤ Fintype.card V) (position : V → X)
    (oldBoundary : E → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 V → InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (Fintype.card V)) :
    ∃ order : Fin (Fintype.card V) ≃ V,
      (∏ edge, initialLinkDistanceFactor (oldBoundary edge) d epsilon
        (initialLinkPairDistance position (graph.endpoints edge))) ≤
      ∏ pair ∈ ((initialLinkPathReplacement large).relabel order).pairs,
        initialLinkRelaxedFactor (newBoundary pair) d epsilon
          (initialLinkPairDistance position pair) := by
  let kept := initialLinkCloseEdgeSet graph position oldBoundary epsilon
  let closeGraph := graph.edgeSubgraph kept
  let component : V → Fin (Fintype.card closeGraph.Component) :=
    fun vertex => Fintype.equivFin closeGraph.Component (closeGraph.componentOf vertex)
  have sameClose : ∀ first second, component first = component second →
      dist (position first) (position second) < initialLinkRelaxedThreshold d epsilon := by
    intro first second same
    have sameComponent := (closeGraph.componentOf_eq_iff first second).mp
      ((Fintype.equivFin closeGraph.Component).injective same)
    have reachable := (closeGraph.simpleGraph_reachable_iff first second).mpr sameComponent
    exact (initialLinkCloseComponent_distance_le_card closeGraph.simpleGraph position positive.le
      (initialLinkCloseEdgeSet_adjacent_distance graph position oldBoundary epsilon) reachable).trans_lt
        supportSmall
  obtain ⟨order, _ordered, majorant⟩ := exists_initialLinkGroupedPath_product_bound large
    position component newBoundary positive small sameClose
  refine ⟨order, ?_⟩
  have componentCount := initialLinkForest_deleted_edge_component_count graph forest kept
  have splitCount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
    (fun edge => InitialLinkRetainedClose (oldBoundary edge) epsilon
      (initialLinkPairDistance position (graph.endpoints edge)))
  have exponent : Fintype.card closeGraph.Component - 1 =
      (Finset.univ.filter (fun edge => ¬ InitialLinkRetainedClose (oldBoundary edge) epsilon
        (initialLinkPairDistance position (graph.endpoints edge)))).card := by
    change Fintype.card (graph.edgeSubgraph kept).Component - 1 = _
    rw [componentCount, oneComponent]
    change kept.card + _ = _ at splitCount
    rw [Finset.card_univ] at splitCount
    omega
  rw [initialLinkOriginalProduct_eq_far_pow, ← exponent]
  exact majorant

end

end Boltzmann.Molecule.Section10
