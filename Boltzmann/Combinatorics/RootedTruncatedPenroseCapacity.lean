module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseForest

/-!
# Capacity of the rooted and truncated Penrose exploration

This file proves the finite-order facts behind the early termination in
proof part 4 of Proposition 5.10.  On the non-root vertices of one rooted
component, `discoveryIndex` is exactly the zero-based rank in the discovery
order.  Consequently, whenever `1 <= Lambda` and the full component has at
least `Lambda` vertices, the declaratively truncated component has exactly
`Lambda` vertices.

For `2 <= Lambda`, the last non-root vertex has rank `Lambda - 2`, as used
in the paper's forbidden-set Case 2.  At `Lambda = 1`, the truncated set is
the root singleton and there is no parent edge or last non-root vertex; the
  final theorem records that `ForbiddenCase2Data` is therefore empty at this
  parameter value, consistently with its explicit `2 <= Lambda` field.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

universe uCluster uEdge uRoot

namespace RootedTruncatedPenroseData

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

/-- The non-root vertices of one rooted component. -/
def nonRootComponentVertices
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) : Finset Cluster :=
  (data.rootComponentVertices G root).erase (data.rootCluster root)

omit [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
@[simp]
theorem mem_nonRootComponentVertices_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) (cluster : Cluster) :
    cluster ∈ data.nonRootComponentVertices G root ↔
      cluster ≠ data.rootCluster root ∧
        cluster ∈ data.rootComponentVertices G root := by
  simp [nonRootComponentVertices]

omit [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
/-- Removing the root subtracts exactly one vertex from the component. -/
theorem card_nonRootComponentVertices
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    (data.nonRootComponentVertices G root).card =
      (data.rootComponentVertices G root).card - 1 := by
  exact Finset.card_erase_of_mem
    (data.rootCluster_mem_rootComponentVertices G root)

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Every discovery index is strictly below the number of non-root vertices
in the component. -/
theorem discoveryIndex_lt_nonRootComponent_card
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) {cluster : Cluster}
    (hcluster : cluster ∈ data.nonRootComponentVertices G root) :
    data.discoveryIndex G root cluster <
      (data.nonRootComponentVertices G root).card := by
  classical
  unfold discoveryIndex nonRootComponentVertices
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨cluster, hcluster, ?_⟩
  intro hfiltered
  exact data.discoveryPrecedes_irrefl G root cluster
    (Finset.mem_filter.mp hfiltered).2

omit [DecidableEq Edge] [LinearOrder Root] in
/-- On non-root component vertices, comparing discovery indices is exactly
the discovery order. -/
theorem discoveryIndex_lt_iff_discoveryPrecedes
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) {first second : Cluster}
    (hfirst : first ∈ data.nonRootComponentVertices G root)
    (hsecond : second ∈ data.nonRootComponentVertices G root) :
    data.discoveryIndex G root first < data.discoveryIndex G root second ↔
      data.DiscoveryPrecedes G root first second := by
  have hfirstData :=
    (data.mem_nonRootComponentVertices_iff G root first).mp hfirst
  have hsecondData :=
    (data.mem_nonRootComponentVertices_iff G root second).mp hsecond
  constructor
  · intro hindex
    have hne : first ≠ second := by
      intro heq
      subst second
      exact (Nat.lt_irrefl _ hindex)
    rcases data.discoveryPrecedes_total_of_mem G root
        hfirstData.2 hsecondData.2 hfirstData.1 hsecondData.1 hne with
      hforward | hbackward
    · exact hforward
    · have hreverseIndex := data.discoveryIndex_lt_of_precedes G root
        hsecondData.2 hsecondData.1 hbackward
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt hindex))
        hreverseIndex)
  · exact data.discoveryIndex_lt_of_precedes G root
      hfirstData.2 hfirstData.1

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Discovery indices separate the non-root vertices of a component. -/
theorem discoveryIndex_injective_on_nonRootComponent
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) {first second : Cluster}
    (hfirst : first ∈ data.nonRootComponentVertices G root)
    (hsecond : second ∈ data.nonRootComponentVertices G root)
    (hindex : data.discoveryIndex G root first =
      data.discoveryIndex G root second) :
    first = second := by
  by_contra hne
  have hfirstData :=
    (data.mem_nonRootComponentVertices_iff G root first).mp hfirst
  have hsecondData :=
    (data.mem_nonRootComponentVertices_iff G root second).mp hsecond
  rcases data.discoveryPrecedes_total_of_mem G root
      hfirstData.2 hsecondData.2 hfirstData.1 hsecondData.1 hne with
    hforward | hbackward
  · have hlt := data.discoveryIndex_lt_of_precedes G root
      hfirstData.2 hfirstData.1 hforward
    exact (Nat.ne_of_lt hlt) hindex
  · have hlt := data.discoveryIndex_lt_of_precedes G root
      hsecondData.2 hsecondData.1 hbackward
    exact (Nat.ne_of_lt hlt) hindex.symm

/-- The discovery rank as an element of the finite interval having the same
cardinality as the non-root component. -/
def discoveryRankFin
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root)
    (cluster : data.nonRootComponentVertices G root) :
    Fin (data.nonRootComponentVertices G root).card :=
  ⟨data.discoveryIndex G root cluster.1,
    data.discoveryIndex_lt_nonRootComponent_card G root cluster.2⟩

omit [DecidableEq Edge] [LinearOrder Root] in
theorem discoveryRankFin_injective
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    Function.Injective (data.discoveryRankFin G root) := by
  intro first second heq
  apply Subtype.ext
  apply data.discoveryIndex_injective_on_nonRootComponent G root
      first.2 second.2
  exact Fin.ext_iff.mp heq

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Every finite rank occurs exactly once. -/
theorem discoveryRankFin_bijective
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    Function.Bijective (data.discoveryRankFin G root) := by
  apply (Fintype.bijective_iff_injective_and_card
    (data.discoveryRankFin G root)).2
  refine ⟨data.discoveryRankFin_injective G root, ?_⟩
  simp

/-- The canonical equivalence between non-root component vertices and their
zero-based discovery ranks. -/
def discoveryRankEquivFin
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    data.nonRootComponentVertices G root ≃
      Fin (data.nonRootComponentVertices G root).card :=
  Equiv.ofBijective (data.discoveryRankFin G root)
    (data.discoveryRankFin_bijective G root)

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Every index below the non-root cardinality identifies a unique cluster. -/
theorem existsUnique_discoveryIndex
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) (index : ℕ)
    (hindex : index < (data.nonRootComponentVertices G root).card) :
    ∃! cluster : Cluster,
      cluster ∈ data.nonRootComponentVertices G root ∧
        data.discoveryIndex G root cluster = index := by
  let rank : Fin (data.nonRootComponentVertices G root).card :=
    ⟨index, hindex⟩
  let cluster := (data.discoveryRankEquivFin G root).symm rank
  refine ⟨cluster.1, ⟨cluster.2, ?_⟩, ?_⟩
  · have hrank := (data.discoveryRankEquivFin G root).apply_symm_apply rank
    exact Fin.ext_iff.mp hrank
  · intro other hother
    apply data.discoveryIndex_injective_on_nonRootComponent G root
      hother.1 cluster.2
    calc
      data.discoveryIndex G root other = index := hother.2
      _ = data.discoveryIndex G root cluster.1 := by
        have hrank :=
          (data.discoveryRankEquivFin G root).apply_symm_apply rank
        exact (Fin.ext_iff.mp hrank).symm

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Exactly `cutoff` non-root vertices have discovery rank below `cutoff`,
provided that many non-root vertices exist. -/
theorem card_filter_discoveryIndex_lt
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) (cutoff : ℕ)
    (hcutoff : cutoff ≤ (data.nonRootComponentVertices G root).card) :
    ((data.nonRootComponentVertices G root).filter fun cluster ↦
      data.discoveryIndex G root cluster < cutoff).card = cutoff := by
  classical
  let initial : Finset Cluster :=
    (data.nonRootComponentVertices G root).filter fun cluster ↦
      data.discoveryIndex G root cluster < cutoff
  let rankMap : initial → Fin cutoff := fun cluster ↦
    ⟨data.discoveryIndex G root cluster.1,
      (Finset.mem_filter.mp cluster.2).2⟩
  have hinjective : Function.Injective rankMap := by
    intro first second heq
    apply Subtype.ext
    apply data.discoveryIndex_injective_on_nonRootComponent G root
    · exact (Finset.mem_filter.mp first.2).1
    · exact (Finset.mem_filter.mp second.2).1
    · exact Fin.ext_iff.mp heq
  have hsurjective : Function.Surjective rankMap := by
    intro index
    have hindexFull : index.1 <
        (data.nonRootComponentVertices G root).card :=
      index.2.trans_le hcutoff
    rcases data.existsUnique_discoveryIndex G root index.1 hindexFull with
      ⟨cluster, hcluster, _⟩
    let source : initial :=
      ⟨cluster, Finset.mem_filter.mpr ⟨hcluster.1, hcluster.2 ▸ index.2⟩⟩
    refine ⟨source, ?_⟩
    apply Fin.ext
    exact hcluster.2
  have hcard := Fintype.card_congr
    (Equiv.ofBijective rankMap ⟨hinjective, hsurjective⟩)
  simpa only [Fintype.card_coe, Fintype.card_fin, initial] using hcard

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Exact capacity of the truncated rooted component. -/
theorem card_truncatedRootComponentVertices
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (hone : 1 ≤ Lambda)
    (hlarge : Lambda ≤ (data.rootComponentVertices G root).card) :
    (data.truncatedRootComponentVertices Lambda G root).card = Lambda := by
  classical
  have hcutoff : Lambda - 1 ≤
      (data.nonRootComponentVertices G root).card := by
    rw [data.card_nonRootComponentVertices G root]
    exact Nat.sub_le_sub_right hlarge 1
  have hfiltered := data.card_filter_discoveryIndex_lt
    G root (Lambda - 1) hcutoff
  rw [truncatedRootComponentVertices]
  rw [Finset.card_insert_of_notMem]
  · change
      ((data.nonRootComponentVertices G root).filter fun cluster ↦
        data.discoveryIndex G root cluster < Lambda - 1).card + 1 = Lambda
    rw [hfiltered]
    exact Nat.sub_one_add_one (Nat.ne_of_gt hone)
  · simp

omit [DecidableEq Edge] [LinearOrder Root] in
/-- For `Lambda >= 2`, there is a unique last non-root vertex among the first
`Lambda` discovered vertices, and its rank is `Lambda - 2`. -/
theorem existsUnique_lastTruncatedNonRootCluster
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (htwo : 2 ≤ Lambda)
    (hlarge : Lambda ≤ (data.rootComponentVertices G root).card) :
    ∃! cluster : Cluster,
      cluster ∈ data.truncatedRootComponentVertices Lambda G root ∧
        cluster ≠ data.rootCluster root ∧
          data.discoveryIndex G root cluster = Lambda - 2 := by
  have hindex : Lambda - 2 <
      (data.nonRootComponentVertices G root).card := by
    rw [data.card_nonRootComponentVertices G root]
    omega
  rcases data.existsUnique_discoveryIndex G root (Lambda - 2) hindex with
    ⟨last, hlast, hunique⟩
  refine ⟨last, ?_, ?_⟩
  · have hlastData :=
      (data.mem_nonRootComponentVertices_iff G root last).mp hlast.1
    refine ⟨?_, hlastData.1, hlast.2⟩
    rw [truncatedRootComponentVertices]
    apply Finset.mem_insert.mpr
    apply Or.inr
    exact Finset.mem_filter.mpr
      ⟨hlast.1, by omega⟩
  · intro other hother
    apply hunique other
    refine ⟨?_, hother.2.2⟩
    rw [truncatedRootComponentVertices] at hother
    rcases Finset.mem_insert.mp hother.1 with hroot | hfiltered
    · exact False.elim (hother.2.1 hroot)
    · exact (Finset.mem_filter.mp hfiltered).1

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Every other non-root vertex in the truncation precedes the unique last
one, unless it is that vertex. -/
theorem precedes_or_eq_lastTruncatedNonRootCluster
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (htwo : 2 ≤ Lambda)
    {last cluster : Cluster}
    (hlast : last ∈ data.truncatedRootComponentVertices Lambda G root ∧
      last ≠ data.rootCluster root ∧
        data.discoveryIndex G root last = Lambda - 2)
    (hcluster : cluster ∈ data.truncatedRootComponentVertices Lambda G root)
    (hclusterRoot : cluster ≠ data.rootCluster root) :
    data.DiscoveryPrecedes G root cluster last ∨ cluster = last := by
  have hlastNonRoot : last ∈ data.nonRootComponentVertices G root := by
    rw [data.mem_nonRootComponentVertices_iff]
    refine ⟨hlast.2.1, ?_⟩
    exact data.truncatedRootComponentVertices_subset Lambda G root hlast.1
  have hclusterNonRoot : cluster ∈
      data.nonRootComponentVertices G root := by
    rw [data.mem_nonRootComponentVertices_iff]
    refine ⟨hclusterRoot, ?_⟩
    exact data.truncatedRootComponentVertices_subset Lambda G root hcluster
  by_cases heq : cluster = last
  · exact Or.inr heq
  · apply Or.inl
    rw [← data.discoveryIndex_lt_iff_discoveryPrecedes G root
      hclusterNonRoot hlastNonRoot]
    have hclusterRank : data.discoveryIndex G root cluster < Lambda - 1 := by
      rw [truncatedRootComponentVertices] at hcluster
      rcases Finset.mem_insert.mp hcluster with hroot | hfiltered
      · exact False.elim (hclusterRoot hroot)
      · exact (Finset.mem_filter.mp hfiltered).2
    rw [hlast.2.2]
    have hle : data.discoveryIndex G root cluster ≤ Lambda - 2 := by
      omega
    exact lt_of_le_of_ne hle (by
      intro hrank
      apply heq
      apply data.discoveryIndex_injective_on_nonRootComponent G root
        hclusterNonRoot hlastNonRoot
      exact hrank.trans hlast.2.2.symm)

omit [DecidableEq Edge] [LinearOrder Root] in
/-- At capacity one, the declarative truncation contains only the root. -/
theorem truncatedRootComponentVertices_one
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    data.truncatedRootComponentVertices 1 G root =
      {data.rootCluster root} := by
  classical
  simp [truncatedRootComponentVertices]

omit [DecidableEq Edge] in
/-- The Case 2 boundary cannot be instantiated at `Lambda = 1`: its required
last cluster would have to be both the unique component vertex and distinct
from the root (and the structure now records `2 <= Lambda` explicitly). -/
theorem forbiddenCase2Data_one_isEmpty
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) :
    IsEmpty (ForbiddenCase2Data data 1 F) := by
  constructor
  intro boundary
  have hlastMem : boundary.lastCluster ∈
      data.rootComponentVertices F boundary.r0 :=
    (data.mem_rootLayerVertices_iff F boundary.r0 boundary.q0
      boundary.lastCluster).mp boundary.lastCluster_mem |>.1
  have hrootMem :=
    data.rootCluster_mem_rootComponentVertices F boundary.r0
  have heq : boundary.lastCluster = data.rootCluster boundary.r0 :=
    (Finset.card_le_one.mp boundary.component_card_eq.le)
      boundary.lastCluster hlastMem (data.rootCluster boundary.r0) hrootMem
  exact boundary.lastCluster_ne_root heq

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
