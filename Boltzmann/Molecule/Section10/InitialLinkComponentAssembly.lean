module

public import Boltzmann.Molecule.Section10.InitialLinkReplacementSigma
public import Boltzmann.Molecule.Section10.InitialLinkOriginalSupport
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Returning componentwise replacement paths to the original support

Proposition 10.1, printed page 96. Original connected components are
literal fibers of the original graph's component map. Their replacement
pair sets are joined and returned to the original support by the canonical
sigma-fiber equivalence. Forestness and the complete component partition
are preserved. Original supported forest components have at least two
vertices; this follows from actual incident old links, not a new assumption.
All constructions allow empty original support and an empty component family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics Boltzmann.HardSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.decEq

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Restricting to a genuine component preserves literal forestness. -/
theorem initialLinkComponentSubgraph_isForest
    (graph : FiniteUndirectedMultigraph Vertex Edge) (forest : graph.IsForest)
    (component : graph.Component) : (graph.componentSubgraph component).IsForest := by
  apply (graph.componentSubgraph component).circuitRank_eq_zero_iff_isForest.mp
  have bound : (graph.componentSubgraph component).circuitRank ≤
      ∑ c : graph.Component, (graph.componentSubgraph c).circuitRank :=
    Finset.single_le_sum (fun c _ => (graph.componentSubgraph c).circuitRank_nonneg)
      (Finset.mem_univ component)
  rw [graph.sum_circuitRank_componentSubgraph,
    graph.circuitRank_eq_zero_iff_isForest.mpr forest] at bound
  exact le_antisymm bound (graph.componentSubgraph component).circuitRank_nonneg

/-- The old edge carrier decomposes exactly over its original components. -/
def initialLinkOriginalComponentEdgeEquiv
    (graph : FiniteUndirectedMultigraph Vertex Edge) :
    (Σ c : graph.Component, graph.ComponentEdge c) ≃ Edge :=
  (Equiv.sigmaCongrRight fun c => Equiv.subtypeEquivRight fun edge =>
    graph.edgeInComponent_iff c edge).trans (Equiv.sigmaFiberEquiv graph.edgeComponent)

/-- Exact factorization of the OLD link contribution over components. -/
theorem initialLinkOriginalComponent_product {R : Type*} [CommMonoid R]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (contribution : Edge → R) :
    (∏ edge, contribution edge) =
      ∏ c : graph.Component, ∏ edge : graph.ComponentEdge c, contribution edge.1 := by
  rw [← Fintype.prod_sigma']
  symm
  exact Fintype.prod_equiv (initialLinkOriginalComponentEdgeEquiv graph) _ _ (fun _ => rfl)

/-- Assemble literal replacement pairs and return them to the original vertices. -/
def initialLinkComponentReplacement (graph : FiniteUndirectedMultigraph Vertex Edge)
    (family : ∀ c : graph.Component, InitialLinkReplacement (graph.ComponentVertex c)) :
    InitialLinkReplacement Vertex :=
  (initialLinkSigmaReplacement family).relabel (Equiv.sigmaFiberEquiv graph.componentOf)

theorem initialLinkComponentReplacement_isForest
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (family : ∀ c : graph.Component, InitialLinkReplacement (graph.ComponentVertex c))
    (forests : ∀ c, (family c).graph.IsForest) :
    (initialLinkComponentReplacement graph family).graph.IsForest :=
  InitialLinkReplacement.relabel_isForest _ _
    (initialLinkSigmaReplacement_isForest family forests)

/-- New connectivity is exactly the OLD component partition. -/
theorem initialLinkComponentReplacement_sameComponent_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (family : ∀ c : graph.Component, InitialLinkReplacement (graph.ComponentVertex c))
    (connected : ∀ c (first second : graph.ComponentVertex c),
      (family c).graph.SameComponent first second)
    (first second : Vertex) :
    (initialLinkComponentReplacement graph family).graph.SameComponent first second ↔
      graph.SameComponent first second := by
  let labels := Equiv.sigmaFiberEquiv graph.componentOf
  have relabel := InitialLinkReplacement.relabel_sameComponent_iff
    (initialLinkSigmaReplacement family) labels (labels.symm first) (labels.symm second)
  simp only [Equiv.apply_symm_apply] at relabel
  exact relabel.trans ((initialLinkSigmaReplacement_sameComponent_iff family connected
    (labels.symm first) (labels.symm second)).trans (graph.componentOf_eq_iff first second))

/-- The global NEW pair product equals the products on actual component vertices. -/
theorem initialLinkComponentReplacement_product {R : Type*} [CommMonoid R]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (family : ∀ c : graph.Component, InitialLinkReplacement (graph.ComponentVertex c))
    (contribution : Sym2 Vertex → R) :
    (∏ edge : {pair : Sym2 Vertex //
      pair ∈ (initialLinkComponentReplacement graph family).pairs}, contribution edge.1) =
    ∏ c : graph.Component, ∏ edge : {pair : Sym2 (graph.ComponentVertex c) //
      pair ∈ (family c).pairs}, contribution (Sym2.map Subtype.val edge.1) := by
  rw [initialLinkComponentReplacement, InitialLinkReplacement.relabel_product]
  rw [initialLinkSigmaReplacement_product family (fun pair =>
    contribution (Sym2.map (Equiv.sigmaFiberEquiv graph.componentOf) pair))]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr rfl
  intro edge _
  congr 1
  rw [Sym2.map_map]
  rfl

/-- Every genuine supported forest component has two different incident vertices. -/
theorem originalInitialForest_component_card_two_le {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (component : (equation571InitialPairGraph forest.pairs).Component) :
    2 ≤ Fintype.card ((equation571InitialPairGraph forest.pairs).ComponentVertex component) := by
  let graph := equation571InitialPairGraph forest.pairs
  let vertex : graph.ComponentVertex component := ⟨Quotient.out component, Quotient.out_eq component⟩
  obtain ⟨other, distinct, belongs⟩ := originalInitialForest_exists_other forest vertex.1
  have components : graph.componentOf vertex.1 = graph.componentOf other :=
    (graph.componentOf_eq_iff _ _).mpr (Relation.EqvGen.rel _ _ ⟨⟨_, belongs⟩, rfl⟩)
  let otherVertex : graph.ComponentVertex component := ⟨other, components.symm.trans vertex.2⟩
  have distinctVertices : vertex ≠ otherVertex := by
    intro equal
    exact distinct (congrArg Subtype.val equal).symm
  have bound := Finset.card_le_univ ({vertex, otherVertex} : Finset (graph.ComponentVertex component))
  rw [Finset.card_pair distinctVertices] at bound
  exact bound

/-- Original components support arbitrary enumerated replacement paths. -/
def initialLinkOriginalComponentPaths {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (order : ∀ c : (equation571InitialPairGraph forest.pairs).Component,
      Fin (Fintype.card ((equation571InitialPairGraph forest.pairs).ComponentVertex c)) ≃
        (equation571InitialPairGraph forest.pairs).ComponentVertex c) :
    InitialLinkReplacement (Equation571InitialVertex H0) :=
  initialLinkComponentReplacement (equation571InitialPairGraph forest.pairs)
    (fun c => (initialLinkPathReplacement
      (originalInitialForest_component_card_two_le forest c)).relabel (order c))

theorem initialLinkOriginalComponentPaths_isForest {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (order : ∀ c : (equation571InitialPairGraph forest.pairs).Component,
      Fin (Fintype.card ((equation571InitialPairGraph forest.pairs).ComponentVertex c)) ≃
        (equation571InitialPairGraph forest.pairs).ComponentVertex c) :
    (initialLinkOriginalComponentPaths forest order).graph.IsForest :=
  initialLinkComponentReplacement_isForest _ _
    (fun c => initialLinkRelabeledPath_isForest _ (order c))

theorem initialLinkOriginalComponentPaths_sameComponent_iff {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (order : ∀ c : (equation571InitialPairGraph forest.pairs).Component,
      Fin (Fintype.card ((equation571InitialPairGraph forest.pairs).ComponentVertex c)) ≃
        (equation571InitialPairGraph forest.pairs).ComponentVertex c)
    (first second : Equation571InitialVertex H0) :
    (initialLinkOriginalComponentPaths forest order).graph.SameComponent first second ↔
      (equation571InitialPairGraph forest.pairs).SameComponent first second :=
  initialLinkComponentReplacement_sameComponent_iff _ _
    (fun c => initialLinkRelabeledPath_sameComponent _ (order c)) first second

end
end Boltzmann.Molecule.Section10
