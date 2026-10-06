module

public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.Molecule.DeletedClusterGraphComponents
public import Boltzmann.Molecule.Cutting.Proposition125
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph

/-!
# Point 5: Choice 2 on the original exact T clusters

Theorem 1 needs the Section 14.3 cutting order to start at the cluster of
the original root end. Apply the proved Choice 2 ordering to the literal
all-O-deleted clusters, including empty ends. Exact T membership supplies
both connectedness and the auxiliary forest. The latter proves, rather
than assumes, that every later cluster has exactly one earlier joining
O-atom. The cut execution and its degree counts are subsequent consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterJoinOrder
open Classical RawIncidence Boltzmann.Combinatorics HardSphere
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

include member in
private theorem forest :
    (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).IsForest :=
  (definition57320ClusterGraphForest_iff
    (show Definition57IsSingleLayerAt p.ell M from ⟨member.1, member.2.1⟩)).mpr
    member.2.2.2.2.2.2.1

private def first (atom : M.data.incidence.OAtom) : M.data.incidence.DeletedCluster :=
  M.data.incidence.deletedClusterOfBottomPort
    (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1).first

private def second (atom : M.data.incidence.OAtom) : M.data.incidence.DeletedCluster :=
  M.data.incidence.deletedClusterOfBottomPort
    (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1).second

include member in
private theorem distinct (atom : M.data.incidence.OAtom) : first M atom ≠ second M atom := by
  intro equal
  let G := M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have connected : G.Connects atom (first M atom) (second M atom) := rfl
  have alternate : (G.edgeSubgraph (Finset.univ.erase atom)).SameComponent
      (first M atom) (second M atom) := by rw [equal]; exact Relation.EqvGen.refl _
  have positive := G.toy_circuitRank_pos_of_erase_connected atom _ _ connected alternate
  have zero := G.circuitRank_eq_zero_iff_isForest.mpr (forest M member)
  omega

private def joining : P125Joining M.data.incidence.DeletedCluster M.data.incidence.OAtom where
  clusters := Finset.univ
  joiners := Finset.univ
  sideOne := first M
  sideTwo := second M
  sideOne_mem _ _ := Finset.mem_univ _
  sideTwo_mem _ _ := Finset.mem_univ _
  sides_ne atom _ := distinct M member atom

private theorem joins_iff (atom : M.data.incidence.OAtom)
    (a b : M.data.incidence.DeletedCluster) :
    p125Joins (joining M member) atom a b ↔
      (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).Connects atom a b := by
  change (atom ∈ (Finset.univ : Finset M.data.incidence.OAtom) ∧
    ((first M atom = a ∧ second M atom = b) ∨ (first M atom = b ∧ second M atom = a))) ↔
    Sym2.mk (first M atom) (second M atom) = Sym2.mk a b
  simp only [Finset.mem_univ, true_and, Sym2.eq_iff]

private theorem noCycle : p125NoCycleThrough (joining M member) := by
  intro atom _ path
  let G := M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have transport {a b : M.data.incidence.DeletedCluster}
      (run : Relation.ReflTransGen (p125AdjAvoiding (joining M member) atom) a b) :
      (G.edgeSubgraph (Finset.univ.erase atom)).SameComponent a b := by
    induction run with
    | refl => exact Relation.EqvGen.refl _
    | @tail middle last _ step ih =>
      obtain ⟨other, different, joined⟩ := step
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _
        ⟨⟨other, by simp [different]⟩, (joins_iff M member other middle last).mp joined⟩)
  have alternate := transport path
  have positive := G.toy_circuitRank_pos_of_erase_connected atom _ _ rfl alternate
  have zero := G.circuitRank_eq_zero_iff_isForest.mpr (forest M member)
  omega

include member in
/-- Exact T membership connects every pair of literal deleted clusters.
The whole-molecule root clause supplies the connection; no cluster graph
connectedness is added as a hypothesis. -/
theorem section14_exactT_cluster_connected (a b : M.data.incidence.DeletedCluster) :
    (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).SameComponent a b := by
  have component (cluster : M.data.incidence.DeletedCluster) :
      M.data.incidence.deletedClusterToMoleculeComponent cluster =
        definition57ExactComponentOfLine M (M.section14RootLine member.2.2.2.1) := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    have owner := definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
      M (M.data.incidence.lineOfEdge edge) edge rfl
    have owners := congrArg (definition57ExactComponentOfCluster M) owner
    rw [definition57ExactComponentOfCluster_clusterOfEdge,
      definition57ExactComponentOfCluster_clusterOfLine] at owners
    exact owners.trans (section14_exact_T_connected member _).symm
  exact
    (M.wellFormed.deletedClusterGraph_sameComponent_iff_moleculeComponent_eq a b).mpr
      ((component a).trans (component b).symm)

private theorem connected : p125Connected (joining M member) := by
  intro a ha b hb
  clear ha hb
  have path := section14_exactT_cluster_connected M member a b
  induction path with
  | rel a b adjacent =>
    obtain ⟨atom, joined⟩ := adjacent
    exact Relation.ReflTransGen.single ⟨atom, (joins_iff M member atom a b).mpr joined⟩
  | refl a => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact p125_reflTransGen_symm (fun _ _ h => p125_adj_symm h) ih
  | trans a b c _ _ left right => exact left.trans right

private theorem rooted_order
    (root : M.data.incidence.DeletedCluster) :
    ∃ rank : M.data.incidence.DeletedCluster → ℕ,
      rank root = 0 ∧
      (∀ x ∈ (joining M member).clusters, rank x < (joining M member).clusters.card) ∧
      (∀ x ∈ (joining M member).clusters, ∀ y ∈ (joining M member).clusters,
        rank x = rank y → x = y) ∧
      (∀ x ∈ (joining M member).clusters, rank x ≠ 0 →
        ∃ y ∈ (joining M member).clusters, rank y < rank x ∧ p125Adj (joining M member) x y) := by
  let D := joining M member
  let initial : P125OrderState M.data.incidence.DeletedCluster := ⟨{root}, Finset.univ.erase root, fun _ => 0⟩
  have invariant : P125OrderInvariant D initial := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have same : x = root := Finset.mem_singleton.mp hx
      subst x
      exact Finset.notMem_erase _ _
    · change {root} ∪ Finset.univ.erase root = Finset.univ
      simp
    · intro x _
      change 0 < ({root} : Finset M.data.incidence.DeletedCluster).card
      simp
    · intro x hx y hy _
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    · intro x _
      exact ⟨root, Finset.mem_singleton_self _, rfl⟩
    · intro x _ nonzero
      exact False.elim (nonzero rfl)
  obtain ⟨final, reach, finalInvariant, terminal⟩ :=
    p125_exists_terminal_orderRun (connected M member) initial invariant
  have preserved : P125OrderInvariant D final ∧ root ∈ final.chosen ∧ final.rank root = 0 := by
    clear finalInvariant terminal
    induction reach with
    | refl => exact ⟨invariant, Finset.mem_singleton_self _, rfl⟩
    | @tail mid last _ step ih =>
      refine ⟨p125_orderStep_invariant step ih.1, ?_⟩
      cases step with
      | @start v empty _ =>
        exact False.elim (Finset.notMem_empty root (empty ▸ ih.2.1))
      | @extend u v _ remaining _ =>
        have different : root ≠ v := by
          intro equal
          exact ih.1.disjoint root ih.2.1 (equal.symm ▸ remaining)
        exact ⟨Finset.mem_insert_of_mem ih.2.1,
          (Function.update_of_ne different _ _).trans ih.2.2⟩
  have chosen : final.chosen = D.clusters := by
    rw [← finalInvariant.cover, terminal, Finset.union_empty]
  refine ⟨final.rank, preserved.2.2, ?_, ?_, ?_⟩
  · intro x hx
    rw [← chosen] at hx ⊢
    exact finalInvariant.rank_lt x hx
  · intro x hx y hy equal
    rw [← chosen] at hx hy
    exact finalInvariant.rank_injOn x hx y hy equal
  · intro x hx nonzero
    rw [← chosen] at hx ⊢
    exact finalInvariant.joined x hx nonzero

/-- The original exact T clusters admit Choice 2 beginning at the actual
root cluster. Every other cluster has one and only one original O-atom
joining it to an earlier cluster; empty-end clusters remain in the order. -/
theorem section14_exactT_rooted_cluster_order :
    ∃ rank : M.data.incidence.DeletedCluster → ℕ,
      rank (definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)) = 0 ∧
      (∀ cluster, rank cluster < Fintype.card M.data.incidence.DeletedCluster) ∧
      Function.Injective rank ∧
      (∀ cluster, cluster ≠ definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1) →
        ∃! joined : M.data.incidence.OAtom × M.data.incidence.DeletedCluster,
          (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).Connects
            joined.1 cluster joined.2 ∧ rank joined.2 < rank cluster) := by
  obtain ⟨rank, rootZero, bounded, injective, earlier⟩ := rooted_order M member
    (definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1))
  have injective' : Function.Injective rank := fun a b equal =>
    injective a (Finset.mem_univ _) b (Finset.mem_univ _) equal
  refine ⟨rank, rootZero, ?_, injective', ?_⟩
  · intro cluster
    simpa only [joining, Finset.card_univ] using bounded cluster (Finset.mem_univ _)
  · intro cluster different
    have nonzero : rank cluster ≠ 0 := fun zero => different (injective' (zero.trans rootZero.symm))
    obtain ⟨joined, valid, unique⟩ := p125_exactly_one_joinerBelow (noCycle M member)
      injective earlier (Finset.mem_univ cluster) nonzero
    refine ⟨joined, ⟨(joins_iff M member _ _ _).mp valid.1, valid.2⟩, ?_⟩
    intro other valid
    exact unique other ⟨(joins_iff M member _ _ _).mpr valid.1, valid.2⟩

end
end Boltzmann.Molecule.Section14ClusterJoinOrder
