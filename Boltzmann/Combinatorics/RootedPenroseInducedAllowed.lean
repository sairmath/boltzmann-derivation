module

public import Boltzmann.Combinatorics.RootedPenroseInducedForbidden
public import Boltzmann.Combinatorics.RootedTruncatedPenroseAllowed

/-!
# Literal local discarded and allowed Penrose carriers

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially (5.20)--(5.22), (5.27)--(5.29), and the four
Case-1 forbidden clauses. We use the existing discardedClusters,
discardedInternalEdges, forbiddenSet, penroseAllowedSet and
penroseAllowedPrime definitions without replacing their predicates.

For a region closed under ORIGINAL F-connectivity, local membership is
exact original membership on the internal possible-edge subtype. The
final Finset.map identity retains the SAME original edge identity and
identifies the recomputed local AL-prime carrier, not merely a grouping
of original edges. All original roots and their multiplicities survive
where required by the closed region.

The identities hold for arbitrary finite E and F with Case-1 smallness;
they do not assume a local selection-range inhabitant. When F is an
actual SelectionForest, C486 already constructs that local inhabitant
using inducedSelectionForest. No Case-2, physical molecule/order bridge,
finite-product factorization or operator theorem is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

variable (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)

include closed

omit [LinearOrder Edge] [LinearOrder Root] in
/-- The original discarded cluster carrier restricts literally to kept vertices. -/
theorem mem_discardedClusters_inducedOn_iff
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    cluster ∈ (data.inducedOn kept).discardedClusters (data.inducedEdges kept F) ↔
      cluster.1 ∈ data.discardedClusters F := by
  rw [(data.inducedOn kept).mem_discardedClusters_iff,
    data.mem_discardedClusters_iff,
    data.mem_rootedComponentUnion_inducedOn_iff kept F closed]

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Both endpoints belong to the actual local discarded region exactly
when their original endpoints belong to the original discarded region. -/
theorem edgeInternalTo_discardedClusters_inducedOn_iff
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).EdgeInternalTo
        ((data.inducedOn kept).discardedClusters (data.inducedEdges kept F)) edge ↔
      data.EdgeInternalTo (data.discardedClusters F) edge.1 := by
  constructor
  · rintro ⟨first, firstMember, second, secondMember, joins⟩
    exact ⟨first.1,
      (data.mem_discardedClusters_inducedOn_iff kept F closed first).mp firstMember,
      second.1,
      (data.mem_discardedClusters_inducedOn_iff kept F closed second).mp secondMember,
      (data.inducedOn_edgeJoins_iff kept edge first second).mp joins⟩
  · rintro ⟨first, firstMember, second, secondMember, joins⟩
    have firstKept : first ∈ kept := edge.2 first (by
      change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
      rw [joins]
      exact Sym2.mem_mk_left _ _)
    have secondKept : second ∈ kept := edge.2 second (by
      change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
      rw [joins]
      exact Sym2.mem_mk_right _ _)
    let localFirst : {vertex : Cluster // vertex ∈ kept} := ⟨first, firstKept⟩
    let localSecond : {vertex : Cluster // vertex ∈ kept} := ⟨second, secondKept⟩
    exact ⟨localFirst,
      (data.mem_discardedClusters_inducedOn_iff kept F closed localFirst).mpr firstMember,
      localSecond,
      (data.mem_discardedClusters_inducedOn_iff kept F closed localSecond).mpr secondMember,
      (data.inducedOn_edgeJoins_iff kept edge localFirst localSecond).mpr joins⟩

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Actual possible edges internal to the discarded part, with SAME E and F. -/
theorem mem_discardedInternalEdges_inducedOn_iff (E : Finset Edge)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    edge ∈ (data.inducedOn kept).discardedInternalEdges
        (data.inducedEdges kept E) (data.inducedEdges kept F) ↔
      edge.1 ∈ data.discardedInternalEdges E F := by
  rw [(data.inducedOn kept).mem_discardedInternalEdges_iff,
    data.mem_discardedInternalEdges_iff, data.mem_inducedEdges_iff,
    data.edgeInternalTo_discardedClusters_inducedOn_iff kept F closed]

/-- The actual finite Case-1 forbidden set, including the ambient E restriction. -/
theorem mem_forbiddenSet_case1_inducedOn_iff (E : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    edge ∈ (data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
        (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small)) ↔
      edge.1 ∈ data.forbiddenSet E (.case1 small) := by
  rw [(data.inducedOn kept).mem_forbiddenSet_iff, data.mem_forbiddenSet_iff,
    data.mem_inducedEdges_iff, data.isForbidden_case1_inducedOn_iff kept F closed small]

/-- Membership in the recomputed local AL(F), not a postulated allowed set. -/
theorem mem_penroseAllowedSet_case1_inducedOn_iff (E : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    edge ∈ penroseAllowedSet (data.inducedEdges kept E) (data.inducedEdges kept F)
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small))) ↔
      edge.1 ∈ penroseAllowedSet E F (data.forbiddenSet E (.case1 small)) := by
  simp only [penroseAllowedSet, Finset.mem_sdiff, Finset.mem_union,
    data.mem_inducedEdges_iff,
    data.mem_forbiddenSet_case1_inducedOn_iff kept F closed E small edge]

/-- Membership in the actual local AL-prime after removing its ACTUAL
local discarded-internal edges, with the original edge identity unchanged. -/
theorem mem_penroseAllowedPrime_case1_inducedOn_iff (E : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    edge ∈ penroseAllowedPrime (data.inducedEdges kept E) (data.inducedEdges kept F)
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small)))
        ((data.inducedOn kept).discardedInternalEdges
          (data.inducedEdges kept E) (data.inducedEdges kept F)) ↔
      edge.1 ∈ penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F) := by
  rw [penroseAllowedPrime, penroseAllowedPrime, Finset.mem_sdiff, Finset.mem_sdiff,
    data.mem_penroseAllowedSet_case1_inducedOn_iff kept F closed E small,
    data.mem_discardedInternalEdges_inducedOn_iff kept F closed E]

/-- Exact carrier reconstruction: forgetting only the endpoint membership
proof maps LOCAL AL-prime onto the internal part of ORIGINAL AL-prime. -/
theorem penroseAllowedPrime_case1_inducedOn_map (E : Finset Edge) {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F) :
    (penroseAllowedPrime (data.inducedEdges kept E) (data.inducedEdges kept F)
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small)))
        ((data.inducedOn kept).discardedInternalEdges
          (data.inducedEdges kept E) (data.inducedEdges kept F))).map
        (Function.Embedding.subtype
          fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept) =
      (penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F)).filter
          (fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept) := by
  classical
  ext edge
  constructor
  · intro member
    obtain ⟨localEdge, localMember, rfl⟩ := Finset.mem_map.mp member
    exact Finset.mem_filter.mpr
      ⟨(data.mem_penroseAllowedPrime_case1_inducedOn_iff kept F closed E small localEdge).mp
        localMember, localEdge.2⟩
  · intro member
    obtain ⟨originalMember, internal⟩ := Finset.mem_filter.mp member
    exact Finset.mem_map.mpr ⟨⟨edge, internal⟩,
      (data.mem_penroseAllowedPrime_case1_inducedOn_iff kept F closed E small
        ⟨edge, internal⟩).mpr originalMember, rfl⟩

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
