module

public import Boltzmann.Combinatorics.RootedPenroseInducedSelection

/-!
# Actual Case-1 forbidden clauses under complete-component restriction

Locked source: Definition 5.7(2b) and the COMPLETE Proposition 5.10 proof,
printed pages 41--47, particularly the four original Case-1 forbidden
clauses on pages 46--47. The possible-edge and root carriers are the
literal subtypes constructed in C1471, with their inherited orders.

Closure is for the ORIGINAL F-connectivity, not the ambient possible-edge
graph. Root layers, their union and every preceding-layer competitor are
transported with original vertex/edge identities. In clause (3), every
original competing edge is proved internal before local uniqueness is
used. In clause (4), a hypothetical original root of the outside endpoint
would itself be retained, so quantification over roots loses nothing.

No forbidden predicate is redefined. The final theorem compares the
existing Case-1 predicates at the SAME capacity. It does not assert
Case-2 locality, an AL-prime identity or physical operator factorization.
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

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
private theorem endpoints_mem_kept_of_induced_edge
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept})
    {first second : Cluster} (joins : data.EdgeJoins edge.1 first second) :
    first ∈ kept ∧ second ∈ kept := by
  change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at joins
  constructor
  · apply edge.2 first
    rw [joins]
    exact Sym2.mem_mk_left _ _
  · apply edge.2 second
    rw [joins]
    exact Sym2.mem_mk_right _ _

variable (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)

include closed

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Membership in each retained root component is literal original membership. -/
theorem mem_rootComponentVertices_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    cluster ∈ (data.inducedOn kept).rootComponentVertices (data.inducedEdges kept F) root ↔
      cluster.1 ∈ data.rootComponentVertices F root.1 := by
  rw [(data.inducedOn kept).mem_rootComponentVertices_iff,
    data.mem_rootComponentVertices_iff]
  exact data.sameComponentAt_inducedOn_iff kept F closed
    ((data.inducedOn kept).rootCluster root) cluster

omit [LinearOrder Edge] [LinearOrder Root] in
/-- The same root-distance layer, not a relabeled or re-rooted layer. -/
theorem mem_rootLayerVertices_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept}) (q : ℕ)
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    cluster ∈ (data.inducedOn kept).rootLayerVertices (data.inducedEdges kept F) root q ↔
      cluster.1 ∈ data.rootLayerVertices F root.1 q := by
  rw [(data.inducedOn kept).mem_rootLayerVertices_iff,
    data.mem_rootLayerVertices_iff,
    data.mem_rootComponentVertices_inducedOn_iff kept F closed,
    data.rootDistance_inducedOn_eq kept F closed]

omit [LinearOrder Edge] [LinearOrder Root] in
/-- All rooted components, including repeated original roots, are retained
exactly on the chosen closed region. -/
theorem mem_rootedComponentUnion_inducedOn_iff
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    cluster ∈ (data.inducedOn kept).rootedComponentUnion (data.inducedEdges kept F) ↔
      cluster.1 ∈ data.rootedComponentUnion F := by
  rw [(data.inducedOn kept).mem_rootedComponentUnion_iff,
    data.mem_rootedComponentUnion_iff]
  constructor
  · rintro ⟨root, member⟩
    exact ⟨root.1,
      (data.mem_rootComponentVertices_inducedOn_iff kept F closed root cluster).mp member⟩
  · rintro ⟨root, member⟩
    have rootKept := closed cluster.2
      ((data.mem_rootComponentVertices_iff F root cluster.1).mp member).symm
    exact ⟨⟨root, rootKept⟩,
      (data.mem_rootComponentVertices_inducedOn_iff kept F closed
        ⟨root, rootKept⟩ cluster).mpr member⟩

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Joining an original distance layer is unchanged for an internal edge. -/
theorem joinsLayerToCluster_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept}) (q : ℕ)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).JoinsLayerToCluster (data.inducedEdges kept F) root q edge cluster ↔
      data.JoinsLayerToCluster F root.1 q edge.1 cluster.1 := by
  constructor
  · rintro ⟨earlier, layer, joins⟩
    exact ⟨earlier.1,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root q earlier).mp layer,
      (data.inducedOn_edgeJoins_iff kept edge earlier cluster).mp joins⟩
  · rintro ⟨earlier, layer, joins⟩
    have earlierKept := closed root.2
      ((data.mem_rootComponentVertices_iff F root.1 earlier).mp
        ((data.mem_rootLayerVertices_iff F root.1 q earlier).mp layer).1)
    exact ⟨⟨earlier, earlierKept⟩,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root q
        ⟨earlier, earlierKept⟩).mpr layer,
      (data.inducedOn_edgeJoins_iff kept edge ⟨earlier, earlierKept⟩ cluster).mpr joins⟩

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
private theorem endpoints_mem_kept_of_joinsLayerToCluster
    (root : {root : Root // data.rootCluster root ∈ kept}) (q : ℕ)
    (cluster : {cluster : Cluster // cluster ∈ kept}) (edge : Edge)
    (joins : data.JoinsLayerToCluster F root.1 q edge cluster.1) :
    ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept := by
  obtain ⟨earlier, layer, connects⟩ := joins
  have earlierKept := closed root.2
    ((data.mem_rootComponentVertices_iff F root.1 earlier).mp
      ((data.mem_rootLayerVertices_iff F root.1 q earlier).mp layer).1)
  intro vertex member
  change data.clusterGraph.endpoints edge = Sym2.mk earlier cluster.1 at connects
  rw [connects, Sym2.mem_iff] at member
  rcases member with rfl | rfl
  · exact earlierKept
  · exact cluster.2

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Original Case-1 clause (1), with its actual rooted-component union. -/
theorem forbiddenClause1Within_rootedComponentUnion_inducedOn_iff
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).ForbiddenClause1Within (data.inducedEdges kept F)
        ((data.inducedOn kept).rootedComponentUnion (data.inducedEdges kept F)) edge ↔
      data.ForbiddenClause1Within F (data.rootedComponentUnion F) edge.1 := by
  constructor
  · rintro ⟨first, firstMember, second, secondMember, different, joins⟩
    exact ⟨first.1,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed first).mp firstMember,
      second.1,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed second).mp secondMember,
      fun connected => different
        ((data.sameComponentAt_inducedOn_iff kept F closed first second).mpr connected),
      (data.inducedOn_edgeJoins_iff kept edge first second).mp joins⟩
  · rintro ⟨first, firstMember, second, secondMember, different, joins⟩
    obtain ⟨firstKept, secondKept⟩ := endpoints_mem_kept_of_induced_edge data kept edge joins
    let localFirst : {vertex : Cluster // vertex ∈ kept} := ⟨first, firstKept⟩
    let localSecond : {vertex : Cluster // vertex ∈ kept} := ⟨second, secondKept⟩
    exact ⟨localFirst,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localFirst).mpr firstMember,
      localSecond,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localSecond).mpr secondMember,
      fun connected => different
        ((data.sameComponentAt_inducedOn_iff kept F closed localFirst localSecond).mp connected),
      (data.inducedOn_edgeJoins_iff kept edge localFirst localSecond).mpr joins⟩

omit [LinearOrder Edge] in
/-- Original Case-1 clause (2), retaining the actual component leader and layers. -/
theorem forbiddenClause2Within_rootedComponentUnion_inducedOn_iff
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).ForbiddenClause2Within (data.inducedEdges kept F)
        ((data.inducedOn kept).rootedComponentUnion (data.inducedEdges kept F)) edge ↔
      data.ForbiddenClause2Within F (data.rootedComponentUnion F) edge.1 := by
  constructor
  · rintro ⟨root, leader, q, q', first, firstMember, second, secondMember,
      firstLayer, secondLayer, gap, joins⟩
    exact ⟨root.1, (data.isComponentLeader_inducedOn_iff kept F closed root).mp leader,
      q, q', first.1,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed first).mp firstMember,
      second.1,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed second).mp secondMember,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root q first).mp firstLayer,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root q' second).mp secondLayer,
      gap, (data.inducedOn_edgeJoins_iff kept edge first second).mp joins⟩
  · rintro ⟨root, leader, q, q', first, firstMember, second, secondMember,
      firstLayer, secondLayer, gap, joins⟩
    obtain ⟨firstKept, secondKept⟩ := endpoints_mem_kept_of_induced_edge data kept edge joins
    have rootKept := closed firstKept
      ((data.mem_rootComponentVertices_iff F root first).mp
        ((data.mem_rootLayerVertices_iff F root q first).mp firstLayer).1).symm
    let localRoot : {root : Root // data.rootCluster root ∈ kept} := ⟨root, rootKept⟩
    let localFirst : {vertex : Cluster // vertex ∈ kept} := ⟨first, firstKept⟩
    let localSecond : {vertex : Cluster // vertex ∈ kept} := ⟨second, secondKept⟩
    exact ⟨localRoot,
      (data.isComponentLeader_inducedOn_iff kept F closed localRoot).mpr leader,
      q, q', localFirst,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localFirst).mpr firstMember,
      localSecond,
      (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localSecond).mpr secondMember,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed localRoot q localFirst).mpr firstLayer,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed localRoot q' localSecond).mpr secondLayer,
      gap, (data.inducedOn_edgeJoins_iff kept edge localFirst localSecond).mpr joins⟩

/-- Original clause (3), including uniqueness among ALL original selected
competitors, not merely those already supplied as local edges. -/
theorem forbiddenClause3Within_rootedComponentUnion_inducedOn_iff
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).ForbiddenClause3Within (data.inducedEdges kept F)
        ((data.inducedOn kept).rootedComponentUnion (data.inducedEdges kept F)) edge ↔
      data.ForbiddenClause3Within F (data.rootedComponentUnion F) edge.1 := by
  constructor
  · rintro ⟨root, leader, q, Q, Qmember, K, Kmember, Qlayer, Klayer,
      notMember, joins, selected, selectedMember, selectedJoins, unique, earlier⟩
    refine ⟨root.1, (data.isComponentLeader_inducedOn_iff kept F closed root).mp leader,
      q, Q.1, (data.mem_rootedComponentUnion_inducedOn_iff kept F closed Q).mp Qmember,
      K.1, (data.mem_rootedComponentUnion_inducedOn_iff kept F closed K).mp Kmember,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root q Q).mp Qlayer,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed root (q + 1) K).mp Klayer,
      fun member => notMember ((data.mem_inducedEdges_iff kept F edge).mpr member),
      (data.inducedOn_edgeJoins_iff kept edge Q K).mp joins,
      selected.1, (data.mem_inducedEdges_iff kept F selected).mp selectedMember,
      (data.joinsLayerToCluster_inducedOn_iff kept F closed root q selected K).mp selectedJoins,
      ?_, earlier⟩
    intro other otherMember otherJoins
    have internal := endpoints_mem_kept_of_joinsLayerToCluster data kept F closed
      root q K other otherJoins
    exact congrArg Subtype.val (unique ⟨other, internal⟩
      ((data.mem_inducedEdges_iff kept F ⟨other, internal⟩).mpr otherMember)
      ((data.joinsLayerToCluster_inducedOn_iff kept F closed root q
        ⟨other, internal⟩ K).mpr otherJoins))
  · rintro ⟨root, leader, q, Q, Qmember, K, Kmember, Qlayer, Klayer,
      notMember, joins, selected, selectedMember, selectedJoins, unique, earlier⟩
    obtain ⟨Qkept, Kkept⟩ := endpoints_mem_kept_of_induced_edge data kept edge joins
    have rootKept := closed Qkept
      ((data.mem_rootComponentVertices_iff F root Q).mp
        ((data.mem_rootLayerVertices_iff F root q Q).mp Qlayer).1).symm
    let localRoot : {root : Root // data.rootCluster root ∈ kept} := ⟨root, rootKept⟩
    let localQ : {vertex : Cluster // vertex ∈ kept} := ⟨Q, Qkept⟩
    let localK : {vertex : Cluster // vertex ∈ kept} := ⟨K, Kkept⟩
    have selectedInternal := endpoints_mem_kept_of_joinsLayerToCluster data kept F closed
      localRoot q localK selected selectedJoins
    let localSelected :
        {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept} :=
      ⟨selected, selectedInternal⟩
    refine ⟨localRoot,
      (data.isComponentLeader_inducedOn_iff kept F closed localRoot).mpr leader,
      q, localQ, (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localQ).mpr Qmember,
      localK, (data.mem_rootedComponentUnion_inducedOn_iff kept F closed localK).mpr Kmember,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed localRoot q localQ).mpr Qlayer,
      (data.mem_rootLayerVertices_inducedOn_iff kept F closed localRoot (q + 1) localK).mpr Klayer,
      fun member => notMember ((data.mem_inducedEdges_iff kept F edge).mp member),
      (data.inducedOn_edgeJoins_iff kept edge localQ localK).mpr joins,
      localSelected, (data.mem_inducedEdges_iff kept F localSelected).mpr selectedMember,
      (data.joinsLayerToCluster_inducedOn_iff kept F closed localRoot q
        localSelected localK).mpr selectedJoins, ?_, earlier⟩
    intro other otherMember otherJoins
    apply Subtype.ext
    exact unique other.1 ((data.mem_inducedEdges_iff kept F other).mp otherMember)
      ((data.joinsLayerToCluster_inducedOn_iff kept F closed localRoot q other localK).mp
        otherJoins)

omit [LinearOrder Edge] [LinearOrder Root] in
/-- Original clause (4), including non-membership in EVERY original rooted
component. A root connected to the retained outside endpoint is itself retained. -/
theorem forbiddenClause4_inducedOn_iff
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).ForbiddenClause4 (data.inducedEdges kept F) edge ↔
      data.ForbiddenClause4 F edge.1 := by
  constructor
  · rintro ⟨root, inside, insideMember, outside, outsideMember, joins⟩
    refine ⟨root.1, inside.1,
      (data.mem_rootComponentVertices_inducedOn_iff kept F closed root inside).mp insideMember,
      outside.1, ?_, (data.inducedOn_edgeJoins_iff kept edge inside outside).mp joins⟩
    intro otherRoot member
    have rootKept := closed outside.2
      ((data.mem_rootComponentVertices_iff F otherRoot outside.1).mp member).symm
    exact outsideMember ⟨otherRoot, rootKept⟩
      ((data.mem_rootComponentVertices_inducedOn_iff kept F closed
        ⟨otherRoot, rootKept⟩ outside).mpr member)
  · rintro ⟨root, inside, insideMember, outside, outsideMember, joins⟩
    obtain ⟨insideKept, outsideKept⟩ := endpoints_mem_kept_of_induced_edge data kept edge joins
    have rootKept := closed insideKept
      ((data.mem_rootComponentVertices_iff F root inside).mp insideMember).symm
    let localRoot : {root : Root // data.rootCluster root ∈ kept} := ⟨root, rootKept⟩
    let localInside : {vertex : Cluster // vertex ∈ kept} := ⟨inside, insideKept⟩
    let localOutside : {vertex : Cluster // vertex ∈ kept} := ⟨outside, outsideKept⟩
    refine ⟨localRoot, localInside,
      (data.mem_rootComponentVertices_inducedOn_iff kept F closed localRoot localInside).mpr
        insideMember, localOutside, ?_,
      (data.inducedOn_edgeJoins_iff kept edge localInside localOutside).mpr joins⟩
    intro otherRoot member
    exact outsideMember otherRoot.1
      ((data.mem_rootComponentVertices_inducedOn_iff kept F closed otherRoot localOutside).mp
        member)

/-- The existing literal Case-1 forbidden predicate is exactly preserved
on every internal original possible edge, at the SAME original capacity. -/
theorem isForbidden_case1_inducedOn_iff {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).IsForbidden
        (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small)) edge ↔
      data.IsForbidden (.case1 small) edge.1 := by
  simp only [IsForbidden,
    data.forbiddenClause1Within_rootedComponentUnion_inducedOn_iff kept F closed edge,
    data.forbiddenClause2Within_rootedComponentUnion_inducedOn_iff kept F closed edge,
    data.forbiddenClause3Within_rootedComponentUnion_inducedOn_iff kept F closed edge,
    data.forbiddenClause4_inducedOn_iff kept F closed edge]

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
