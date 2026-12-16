module

public import Boltzmann.Molecule.Section14ClusterJoinOrder

/-!
# Point 5: the original recollision number is carried by cyclic clusters

For exact T, the literal auxiliary graph is a connected forest. Its Euler
identity, the actual C-component/deleted-cluster equivalence and the existing
whole C-skeleton rank identity give equality between the original whole
bond rank and the sum of exact cluster ranks. The cap in original T then
bounds rho by Gamma times the number of cyclic clusters. This is the count
consumed by the subsequent Choice 2 good-piece production in (14.30).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.Combinatorics HardSphere
open scoped BigOperators
noncomputable section

private theorem section14_atom_kind_card_partition (M : RawIncidence) :
    Fintype.card M.CAtom + Fintype.card M.OAtom = M.atomCount := by
  have notC (atom : M.Atom) : (¬ M.atomKind atom = .C) ↔ M.atomKind atom = .O := by
    cases M.atomKind atom <;> simp
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun atom : M.Atom => M.atomKind atom = .C)
  simpa only [notC, ← Fintype.card_subtype, Finset.card_univ, Identity.card] using partition

/-- The exact T auxiliary forest puts all original recollision rank in
its literal C-clusters, including the zero contribution of empty clusters. -/
theorem section14_exactT_sum_cluster_rank
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) :
    (∑ cluster : M.data.ExactLayerCluster M.data.layers.bounds.top,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster) =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  let raw := M.data.incidence
  let auxiliary := raw.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  let whole := raw.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts
  let root := M.section14RootLine member.2.2.2.1
  letI : Subsingleton auxiliary.Component := ⟨by
    intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro a b
    exact Quotient.sound (Section14ClusterJoinOrder.section14_exactT_cluster_connected M member a b)⟩
  letI : Unique auxiliary.Component :=
    ⟨⟨auxiliary.componentOf (definition57ExactClusterOfLine M root)⟩,
      fun _ => Subsingleton.elim _ _⟩
  have auxiliaryComponents : Fintype.card auxiliary.Component = 1 := Fintype.card_unique
  have wholeConnected (first second : raw.Line) : whole.SameComponent first second :=
    (raw.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts first second).mpr
      ((section14_exact_T_connected member first).symm.trans
        (section14_exact_T_connected member second))
  letI : Subsingleton whole.Component := ⟨by
    intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro a b
    exact Quotient.sound (wholeConnected a b)⟩
  letI : Unique whole.Component := ⟨⟨whole.componentOf root⟩, fun _ => Subsingleton.elim _ _⟩
  have wholeComponents : Fintype.card whole.Component = 1 := Fintype.card_unique
  have auxiliaryForest : auxiliary.IsForest :=
    (definition57320ClusterGraphForest_iff
      (show Definition57IsSingleLayerAt p.ell M from ⟨member.1, member.2.1⟩)).mpr
      member.2.2.2.2.2.2.1
  have zero := auxiliary.circuitRank_eq_zero_iff_isForest.mpr auxiliaryForest
  change (Fintype.card raw.OAtom : ℤ) - Fintype.card raw.DeletedCluster +
    Fintype.card auxiliary.Component = 0 at zero
  rw [auxiliaryComponents] at zero
  have clusters := Fintype.card_congr (raw.alexanderCComponentEquivDeletedCluster
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts)
  have partition := section14_atom_kind_card_partition raw
  have ranks : (raw.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts).circuitRank = whole.circuitRank := by
    simp only [FiniteUndirectedMultigraph.circuitRank, clusters, wholeComponents, Identity.card]
    omega
  calc
    _ = (raw.cSkeletonBondMultigraph M.wellFormed.linePathWellFormed).circuitRank :=
      ActualExactClusterRankSum.sum_exact_cluster_rank_eq_original_skeleton_rank
        M.data M.wellFormed M.data.layers.bounds.top
        (definition57320_atomLayer_eq_top ⟨member.1, member.2.1⟩)
    _ = (raw.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts).circuitRank :=
      ActualSkeletonRawRankBound.circuitRank_skeleton_eq_cCollision raw
        M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
    _ = whole.circuitRank := ranks
    _ = (raw.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank :=
      (raw.circuitRank_atomBond_eq_lineCollision_of_linePath M.wellFormed.linePathWellFormed
        M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts).symm
    _ = _ := section14_whole_bond_rank_eq_recollisionNumber raw M.wellFormed.bondOrientation

/-- The actual cyclic-cluster count pays for the original rho. The source
T cap supplies Gamma, and every zero-rank cluster contributes exactly zero. -/
theorem section14_exactT_rho_le_cap_mul_cyclic_clusters
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) :
    M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ≤
      (p.recollisionCap : ℤ) *
        ((Finset.univ.filter fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
          0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card : ℤ) := by
  rw [← section14_exactT_sum_cluster_rank M member]
  let rho := fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
    M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster
  have removeZero : (∑ cluster, rho cluster) = ∑ cluster ∈ Finset.univ.filter (fun cluster => 0 < rho cluster), rho cluster := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro cluster _ outside
    have nonpositive : rho cluster ≤ 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using outside
    exact le_antisymm nonpositive
      (M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed _ cluster)
  change (∑ cluster, rho cluster) ≤ _
  rw [removeZero]
  calc
    _ ≤ ∑ _cluster ∈ Finset.univ.filter (fun cluster => 0 < rho cluster), (p.recollisionCap : ℤ) :=
      Finset.sum_le_sum (fun cluster _ => (member.2.2.2.2.1.2.2 cluster).2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end Boltzmann.Molecule
