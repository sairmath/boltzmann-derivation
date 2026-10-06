module

public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.Molecule.ActualExactClusterRankSum
public import Boltzmann.Molecule.ActualSkeletonRawRankBound

/-!
# Definition 14.1: every exact cluster of a single-layer tree has rank zero

Reuse the actual Chapter 9 sum of original exact cluster ranks and the
original whole C-skeleton/raw bond rank comparison. Zero raw recollision
number forces every summand to vanish. The argument includes mixed C/O
trees and collision-free clusters, and does not assume a cluster budget or
a full/all-C molecule. The sole atom layer is derived from its bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

/-- Original zero recollision number produces zero for EVERY exact cluster
in the sole physical layer, retaining empty and C-free clusters. -/
theorem section14_single_layer_tree_cluster_rank_zero
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (singleLayer : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (rhoZero : data.incidence.recollisionNumber wellFormed.bondOrientation Finset.univ = 0)
    (cluster : data.ExactLayerCluster data.layers.bounds.top) :
    data.exactLayerClusterRecollisionNumber wellFormed data.layers.bounds.top cluster = 0 := by
  classical
  have allAtoms (atom : data.incidence.Atom) :
      data.layers.atomLayer atom = data.layers.bounds.top := by
    have bounds := Finset.mem_Icc.mp (data.layers.atomLayer atom).2
    exact Subtype.ext (show (data.layers.atomLayer atom).1 = data.layers.bounds.ellHi by omega)
  have sumEq := ActualExactClusterRankSum.sum_exact_cluster_rank_eq_original_skeleton_rank
    data wellFormed data.layers.bounds.top allAtoms
  have bound := ActualSkeletonRawRankBound.circuitRank_skeleton_le_atomBond
    data.incidence wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts
  rw [section14_whole_bond_rank_eq_recollisionNumber, rhoZero] at bound
  have sumBound : (∑ other : data.ExactLayerCluster data.layers.bounds.top,
      data.exactLayerClusterRecollisionNumber wellFormed data.layers.bounds.top other) ≤ 0 :=
    sumEq.le.trans bound
  have memberBound : data.exactLayerClusterRecollisionNumber wellFormed
      data.layers.bounds.top cluster ≤
      ∑ other : data.ExactLayerCluster data.layers.bounds.top,
        data.exactLayerClusterRecollisionNumber wellFormed data.layers.bounds.top other :=
    Finset.single_le_sum
      (fun other _ => data.exactLayerClusterRecollisionNumber_nonneg wellFormed _ other)
      (Finset.mem_univ cluster)
  exact le_antisymm (memberBound.trans sumBound)
    (data.exactLayerClusterRecollisionNumber_nonneg wellFormed _ cluster)

end

end Boltzmann.Molecule
