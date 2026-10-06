module

public import Boltzmann.Molecule.Section10.InitialLinkPath
public import Boltzmann.Molecule.Section10.InitialLinkReplacementRelabel
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Literal replacement graphs under vertex enumeration

Proposition 10.1, printed page 96: the new path pairs are transported by
an enumeration of the supported vertices. The edge equivalence here is
between two presentations of the NEW pairs only; it never identifies old
forest edges with replacement edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.decEq

namespace InitialLinkReplacement

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The graph with the actual new unordered pairs as its edge identities. -/
def graph (candidate : InitialLinkReplacement V) :
    FiniteUndirectedMultigraph V {pair : Sym2 V // pair ∈ candidate.pairs} where
  endpoints := Subtype.val

/-- Exact transport of the new pair identities under a vertex bijection. -/
def relabelEdgeEquiv (candidate : InitialLinkReplacement V) (labels : V ≃ W) :
    {pair : Sym2 V // pair ∈ candidate.pairs} ≃
      {pair : Sym2 W // pair ∈ (candidate.relabel labels).pairs} :=
  Equiv.ofBijective
    (fun edge => ⟨Sym2.map labels edge.1,
      Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩⟩) (by
    constructor
    · intro first second equal
      exact Subtype.ext (Sym2.map.injective labels.injective (congrArg Subtype.val equal))
    · intro edge
      obtain ⟨pair, belongs, equal⟩ := Finset.mem_image.mp edge.2
      exact ⟨⟨pair, belongs⟩, Subtype.ext equal⟩)

/-- Vertex and edge identities of a replacement commute with relabeling. -/
def relabelGraphIso (candidate : InitialLinkReplacement V) (labels : V ≃ W) :
    FiniteUndirectedMultigraphIso candidate.graph (candidate.relabel labels).graph where
  vertexEquiv := labels
  edgeEquiv := candidate.relabelEdgeEquiv labels
  endpoints_map := fun _ => rfl

theorem relabel_isForest (candidate : InitialLinkReplacement V) (labels : V ≃ W)
    (forest : candidate.graph.IsForest) : (candidate.relabel labels).graph.IsForest :=
  FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    candidate.graph (candidate.relabel labels).graph labels.toEmbedding
    (candidate.relabelEdgeEquiv labels) (fun _ => rfl) forest

theorem relabel_sameComponent_iff (candidate : InitialLinkReplacement V)
    (labels : V ≃ W) (first second : V) :
    (candidate.relabel labels).graph.SameComponent (labels first) (labels second) ↔
      candidate.graph.SameComponent first second :=
  (candidate.relabelGraphIso labels).sameComponent_iff first second

/-- Products run over the literal new pairs, not a surrogate enumeration. -/
theorem relabel_product {R : Type*} [CommMonoid R]
    (candidate : InitialLinkReplacement V) (labels : V ≃ W)
    (contribution : Sym2 W → R) :
    (∏ edge : {pair : Sym2 W // pair ∈ (candidate.relabel labels).pairs},
      contribution edge.1) =
    ∏ edge : {pair : Sym2 V // pair ∈ candidate.pairs},
      contribution (Sym2.map labels edge.1) := by
  symm
  exact Fintype.prod_equiv (candidate.relabelEdgeEquiv labels) _ _ (fun _ => rfl)

end InitialLinkReplacement

/-- The replacement on any finite enumeration is a literal forest. -/
theorem initialLinkRelabeledPath_isForest {V : Type*} [Fintype V]
    (large : 2 ≤ Fintype.card V) (order : Fin (Fintype.card V) ≃ V) :
    ((initialLinkPathReplacement large).relabel order).graph.IsForest :=
  InitialLinkReplacement.relabel_isForest _ order (initialLinkPathGraph_isForest _)

/-- All vertices of the enumerated replacement path remain connected. -/
theorem initialLinkRelabeledPath_sameComponent {V : Type*} [Fintype V]
    (large : 2 ≤ Fintype.card V) (order : Fin (Fintype.card V) ≃ V)
    (first second : V) :
    ((initialLinkPathReplacement large).relabel order).graph.SameComponent first second := by
  have mapped := (InitialLinkReplacement.relabel_sameComponent_iff
    (initialLinkPathReplacement large) order (order.symm first) (order.symm second)).2
      (initialLinkPathGraph_sameComponent _ _ _)
  simpa only [Equiv.apply_symm_apply] using mapped

end
end Boltzmann.Molecule.Section10
