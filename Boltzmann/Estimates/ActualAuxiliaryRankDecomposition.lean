module

public import Boltzmann.HardSphere.AlexanderSourceComponentCarriers
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.ActualSkeletonRawRankBound
public import Boltzmann.Molecule.ActualExactClusterRankSum

/-!
# The actual rank contributed by joining clusters with O-atoms

Proposition 12.9, proof Part 2, printed page 138: joining clusters along
the actual auxiliary forest adds no recollision rank. Expand the ranks
of the actual all-atom and C-only line graphs. Their vertices agree;
their edge difference is exactly the original O-atom carrier. Existing
literal component correspondences identify the remaining difference with
the actual deleted-cluster auxiliary graph, including empty line clusters.

This is the whole-incidence identity to be applied to an ACTUAL singleton
component restriction. It does not infer individual component equalities
from a global sum and does not yet assert the terminal Gamma bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

namespace RawIncidence

private def c2613_lineComponentEquiv (M : RawIncidence)
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.lineCollisionGraph bottom).Component ≃ M.MoleculeComponent where
  toFun := Quotient.lift (M.moleculeComponentOfLine path.lineEnds) fun u v same =>
    (M.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      path top bottom u v).mp same
  invFun := M.lineCollisionComponentOfMoleculeComponent bottom
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro line
    exact ((M.componentOf_eq_lineCollisionComponent_iff path top bottom
      (M.moleculeComponentOfLine path.lineEnds line) line).mpr rfl).symm
  right_inv component := by
    change M.moleculeComponentOfLine path.lineEnds
      (M.lineOfEdge (Quotient.out component)) = component
    exact (M.moleculeComponentOfEdge_eq_componentOfLine_of_owner path
      _ (Quotient.out component) rfl).symm.trans (Quotient.out_eq component)

private theorem c2613_atom_partition (M : RawIncidence) :
    (Fintype.card M.Atom : ℤ) = Fintype.card M.CAtom + Fintype.card M.OAtom := by
  classical
  let complement : {a : M.Atom // ¬ M.atomKind a = .C} ≃ M.OAtom :=
    Equiv.subtypeEquivRight fun atom => by cases M.atomKind atom <;> simp
  have counts := Fintype.card_congr (Equiv.sumCompl fun a : M.Atom => M.atomKind a = .C)
  rw [Fintype.card_sum, Fintype.card_congr complement] at counts
  exact_mod_cast counts.symm

/-- The precise rank added by the literal O-atoms equals the rank of the
actual auxiliary graph. No forest or supplied component-count identity. -/
theorem circuitRank_lineCollision_eq_cCollision_add_deletedCluster
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.lineCollisionGraph bottom).circuitRank =
      (M.cCollisionLineGraph bottom).circuitRank +
        (M.deletedClusterGraph bottom).circuitRank := by
  have atoms := c2613_atom_partition M
  have collisions := Fintype.card_congr
    (M.alexanderCComponentEquivDeletedCluster path top bottom)
  have components := Fintype.card_congr
    ((c2613_lineComponentEquiv M path top bottom).trans
      (M.deletedClusterGraphComponentEquivMoleculeComponent path bottom).symm)
  simp only [FiniteUndirectedMultigraph.circuitRank]
  rw [collisions, components]
  omega

/-- For the actual auxiliary forest, joining C-clusters contributes zero
rank to the original atom/bond graph. Empty and O-only components remain. -/
theorem circuitRank_atomBond_eq_skeleton_of_deletedCluster_forest
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (forest : (M.deletedClusterGraph bottom).IsForest) :
    (M.atomBondMultigraph path.bondOrientation).circuitRank =
      (M.cSkeletonBondMultigraph path).circuitRank := by
  rw [M.circuitRank_atomBond_eq_lineCollision_of_linePath path top bottom,
    M.circuitRank_lineCollision_eq_cCollision_add_deletedCluster path top bottom,
    ((M.deletedClusterGraph bottom).circuitRank_eq_zero_iff_isForest).mpr forest,
    add_zero]
  exact (ActualSkeletonRawRankBound.circuitRank_skeleton_eq_cCollision
    M path top bottom).symm

end RawIncidence

/-- On an actual single-layer molecule, the exact cluster rank sum is its
original whole atom/bond rank under the actual auxiliary forest. This is
ready for a canonical singleton component restriction, not a termwise
consequence asserted from an aggregate identity. -/
theorem MoleculeData.sum_exactCluster_rank_eq_atomBond_of_forest
    (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (forest : (data.incidence.deletedClusterGraph wf.atomsHaveTwoBottomPorts).IsForest) :
    (∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wf layer cluster) =
        (data.incidence.atomBondMultigraph wf.bondOrientation).circuitRank := by
  exact (ActualExactClusterRankSum.sum_exact_cluster_rank_eq_original_skeleton_rank
    data wf layer singleLayer).trans
      (data.incidence.circuitRank_atomBond_eq_skeleton_of_deletedCluster_forest
        wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts forest).symm

end

end Boltzmann.Molecule
