module

public import Boltzmann.Molecule.Section10.InitialLinkTreeMajorant
public import Boltzmann.Molecule.Section10.InitialLinkComponentAssembly

/-!
# Proposition 10.1 on the entire original initial-link forest

Source: equations (10.1)--(10.2), printed pages 95--96 of the locked
arXiv:2408.07818v3 paper. Each original connected component receives its
actually constructed close-component-sorted path. The component assembly
retains the exact original vertex support and connected-component partition,
including empty support. Its literal new-pair product majorizes the literal
original-edge product. Nonnegativity then gives the sum over the complete,
position-independent degree-one-or-two replacement family.

The only scalar restrictions are positive epsilon at most one and the
explicit finite-size triangle condition. The separate uniform smallness
result derives that condition from any fixed logarithmic support bound.
No endpoint-preserving equivalence between old and new edge carriers, target
normalization, or Proposition 7.2 counting assertion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

theorem initialLinkPairDistance_map {V W X : Type*} [PseudoMetricSpace X]
    (position : V → X) (map : W → V) (pair : Sym2 W) :
    initialLinkPairDistance position (Sym2.map map pair) =
      initialLinkPairDistance (position ∘ map) pair := by
  induction pair using Sym2.inductionOn with
  | _ first second => rfl

private theorem initialLinkComponent_distance {V E X : Type*}
    [Fintype V] [Fintype E] [PseudoMetricSpace X]
    (graph : FiniteUndirectedMultigraph V E) (position : V → X)
    (component : graph.Component) (edge : graph.ComponentEdge component) :
    initialLinkPairDistance (position ∘ Subtype.val)
      ((graph.componentSubgraph component).endpoints edge) =
        initialLinkPairDistance position (graph.endpoints edge.1) := by
  obtain ⟨first, second, endpoints⟩ := graph.exists_endpoint_pair edge.1
  have firstMem : graph.componentOf first = component :=
    edge.2 first (endpoints.symm ▸ Sym2.mem_mk_left _ _)
  have secondMem : graph.componentOf second = component :=
    edge.2 second (endpoints.symm ▸ Sym2.mem_mk_right _ _)
  simp only [FiniteUndirectedMultigraph.componentSubgraph, endpoints, Sym2.map_mk,
    graph.toComponentVertex_of_mem firstMem, graph.toComponentVertex_of_mem secondMem,
    initialLinkPairDistance, Sym2.lift_mk, Function.comp_apply]

/-- A genuinely constructed path forest majorizes every original supported
forest. The exact original component partition is retained, including empty
support. No relation between old and new edge identities is assumed. -/
theorem exists_initialLinkForest_majorant
    {H0 : Finset ℕ} {X : Type*} [PseudoMetricSpace X]
    (forest : Equation571InitialForestSummand H0)
    (position : Equation571InitialVertex H0 → X)
    (oldBoundary : forest.Edge → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex H0) → InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon H0.card) :
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex H0),
      candidate.graph.IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph forest.pairs).SameComponent first second) ∧
      (∏ edge : forest.Edge, initialLinkDistanceFactor (oldBoundary edge) d epsilon
        (initialLinkPairDistance position edge.1)) ≤
      ∏ pair ∈ candidate.pairs,
        initialLinkRelaxedFactor (newBoundary pair) d epsilon (initialLinkPairDistance position pair) := by
  let graph := equation571InitialPairGraph forest.pairs
  have each : ∀ c : graph.Component, ∃ order :
      Fin (Fintype.card (graph.ComponentVertex c)) ≃ graph.ComponentVertex c,
      (∏ edge : graph.ComponentEdge c,
        initialLinkDistanceFactor (oldBoundary edge.1) d epsilon
          (initialLinkPairDistance position (graph.endpoints edge.1))) ≤
      ∏ pair ∈ ((initialLinkPathReplacement
        (originalInitialForest_component_card_two_le forest c)).relabel order).pairs,
        initialLinkRelaxedFactor (newBoundary (Sym2.map Subtype.val pair)) d epsilon
          (initialLinkPairDistance position (Sym2.map Subtype.val pair)) := by
    intro c
    have sizeBound : Fintype.card (graph.ComponentVertex c) ≤ H0.card := by
      have bound := Fintype.card_subtype_le (fun vertex => graph.componentOf vertex = c)
      simpa only [Equation571InitialVertex, Fintype.card_coe] using bound
    have localSmall : InitialLinkSupportSmall d epsilon
        (Fintype.card (graph.ComponentVertex c)) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast sizeBound) positive.le).trans_lt supportSmall
    obtain ⟨order, bound⟩ := exists_initialLinkTree_majorant
      (graph.componentSubgraph c) (initialLinkComponentSubgraph_isForest graph forest.forest c)
      (graph.card_component_componentSubgraph c)
      (originalInitialForest_component_card_two_le forest c) (position ∘ Subtype.val)
      (fun edge => oldBoundary edge.1) (fun pair => newBoundary (Sym2.map Subtype.val pair))
      positive small localSmall
    refine ⟨order, ?_⟩
    simpa only [initialLinkComponent_distance, initialLinkPairDistance_map] using bound
  choose order bound using each
  let family := fun c => (initialLinkPathReplacement
    (originalInitialForest_component_card_two_le forest c)).relabel (order c)
  let candidate := initialLinkOriginalComponentPaths forest order
  refine ⟨candidate, initialLinkOriginalComponentPaths_isForest forest order,
    initialLinkOriginalComponentPaths_sameComponent_iff forest order, ?_⟩
  rw [initialLinkOriginalComponent_product graph]
  let contribution := fun pair => initialLinkRelaxedFactor (newBoundary pair) d epsilon
    (initialLinkPairDistance position pair)
  have newProduct :
      (∏ pair ∈ (initialLinkComponentReplacement graph family).pairs, contribution pair) =
      ∏ c : graph.Component, ∏ pair ∈ (family c).pairs,
        contribution (Sym2.map Subtype.val pair) := by
    calc
      _ = ∏ edge : {pair // pair ∈ (initialLinkComponentReplacement graph family).pairs},
          contribution edge.1 :=
        Finset.prod_subtype _ (fun _ => Iff.rfl) contribution
      _ = ∏ c : graph.Component,
          ∏ edge : {pair // pair ∈ (family c).pairs},
            contribution (Sym2.map Subtype.val edge.1) :=
        initialLinkComponentReplacement_product graph family contribution
      _ = _ := by
        apply Finset.prod_congr rfl
        intro c _
        exact (Finset.prod_subtype (family c).pairs (fun _ => Iff.rfl)
          (fun pair => contribution (Sym2.map Subtype.val pair))).symm
  change (∏ c : graph.Component, ∏ edge : graph.ComponentEdge c, _) ≤
    ∏ pair ∈ (initialLinkComponentReplacement graph family).pairs, _
  change (∏ c : graph.Component, ∏ edge : graph.ComponentEdge c, _) ≤
    ∏ pair ∈ (initialLinkComponentReplacement graph family).pairs, contribution pair
  rw [newProduct]
  apply Finset.prod_le_prod₀
  · intro c _
    exact Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos _ positive).le)
  · intro c _
    exact bound c

/-- Equation (10.1) over the complete, position-independent printed
candidate family, derived from the actual path-forest construction. -/
theorem initialLinkForest_factor_le_sum
    {H0 : Finset ℕ} {X : Type*} [PseudoMetricSpace X]
    (forest : Equation571InitialForestSummand H0)
    (position : Equation571InitialVertex H0 → X)
    (oldBoundary : forest.Edge → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex H0) → InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon H0.card) :
    (∏ edge : forest.Edge, initialLinkDistanceFactor (oldBoundary edge) d epsilon
      (initialLinkPairDistance position edge.1)) ≤
    ∑ candidate : InitialLinkReplacement (Equation571InitialVertex H0),
      ∏ pair ∈ candidate.pairs, initialLinkRelaxedFactor (newBoundary pair) d epsilon
        (initialLinkPairDistance position pair) := by
  obtain ⟨candidate, _forest, _components, majorant⟩ := exists_initialLinkForest_majorant
    forest position oldBoundary newBoundary positive small supportSmall
  apply majorant.trans
  apply Finset.single_le_sum _ (Finset.mem_univ candidate)
  intro other _
  exact Finset.prod_nonneg
    (fun pair _ => (initialLinkRelaxedFactor_pos (newBoundary pair) positive).le)

end

end Boltzmann.Molecule.Section10
