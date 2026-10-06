module

public import Boltzmann.Molecule.ActualExactClusterRankSum
public import Boltzmann.Molecule.ActualLayerRawRecollisionTransport
public import Boltzmann.Molecule.ActualSkeletonRawRankBound
public import Boltzmann.Molecule.LayerCutClusterRecollision
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# The actual original layer and Definition7.1 deletion budget

Locked arXiv:2408.07818v3, printed93, Proposition9.8 Part3.
Transport the COMPLETE exact-cluster sum to the actual temporal piece.
Its single-layer property is constructed, not supplied. Exact cluster
rank additivity, actual skeleton rank comparison and the literal raw
bond-carrier isomorphism give the original induced-layer recollision
bound. No equality is inferred termwise from a total sum; no all-O
deletion realization, forest or target budget is assumed here.

Original isolated empty lines and collision-free clusters remain present.
The original integer-valued recollision number is compared with its
nonnegative natural conversion only after the exact graph argument.
Definition7.1 then bounds the sum over all original physical layers.
The last consumer applies to the deletion sets actually constructed in
C1729/C1736; it retains their exact proved cluster-sum premise.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerRecollisionBudget

open Classical
open scoped BigOperators

noncomputable section

/-- The complete exact C-cluster rank sum is bounded by the ORIGINAL
raw induced-layer recollision number, without a forest premise. -/
theorem sum_exact_cluster_rank_le_original_layer_recollision
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    (∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster) ≤
      data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) := by
  let output := data.layerCutMoleculeData h layer
  let outputWF := data.layerCutMoleculeData_wellFormed h layer
  let sole := data.layerCutSoleLayer layer
  have sameSum : (∑ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber h layer cluster) =
      ∑ cluster : output.ExactLayerCluster sole,
        output.exactLayerClusterRecollisionNumber outputWF sole cluster := by
    refine Fintype.sum_equiv (data.layerCutExactClusterEquiv h layer) _ _ ?_
    intro cluster
    exact data.layerCutExactClusterRecollisionNumber_map h layer cluster
  calc
    _ = ∑ cluster : output.ExactLayerCluster sole,
        output.exactLayerClusterRecollisionNumber outputWF sole cluster := sameSum
    _ = (output.incidence.cSkeletonBondMultigraph outputWF.linePathWellFormed).circuitRank :=
      ActualExactClusterRankSum.sum_exact_cluster_rank_eq_original_skeleton_rank
        output outputWF sole (fun _ => rfl)
    _ ≤ (output.incidence.atomBondMultigraph outputWF.bondOrientation).circuitRank :=
      ActualSkeletonRawRankBound.circuitRank_skeleton_le_atomBond output.incidence
        outputWF.linePathWellFormed outputWF.atomsHaveTwoTopPorts outputWF.atomsHaveTwoBottomPorts
    _ = _ := ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
      data h layer

/-- All original cluster ranks together are charged to the SAME
Definition7.1 rho, retaining every original layer and empty cluster. -/
theorem sum_exact_cluster_rank_le_definition71Rho
    (M : LabeledMolecule) :
    (∑ layer : AtomLayer M.data.layers.bounds, ∑ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) ≤
      (M.definition71Rho : ℤ) := by
  have layerBound (layer : AtomLayer M.data.layers.bounds) :
      (∑ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) ≤
        ((M.layerRecollisionNumber layer).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (M.layerRecollisionNumber_nonneg layer)]
    exact sum_exact_cluster_rank_le_original_layer_recollision M.data M.wellFormed layer
  have sumBound := Finset.sum_le_sum (fun layer (_ : layer ∈ (Finset.univ :
    Finset (AtomLayer M.data.layers.bounds))) => layerBound layer)
  have naturalBound : (∑ layer : AtomLayer M.data.layers.bounds,
      (M.layerRecollisionNumber layer).toNat) ≤ M.definition71Rho := by
    unfold LabeledMolecule.definition71Rho
    omega
  calc
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        ((M.layerRecollisionNumber layer).toNat : ℤ) := sumBound
    _ = ((∑ layer : AtomLayer M.data.layers.bounds,
        (M.layerRecollisionNumber layer).toNat : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ ≤ _ := by exact_mod_cast naturalBound

/-- The constructed actual deletion family's proved cluster budget now
implies the original natural rho bound, without changing its carrier. -/
theorem total_deletion_le_definition71Rho
    (M : LabeledMolecule)
    (removed : ∀ layer : AtomLayer M.data.layers.bounds,
      Finset (M.data.layerCutMoleculeData M.wellFormed layer).incidence.Atom)
    (budget : (∑ layer : AtomLayer M.data.layers.bounds, ((removed layer).card : ℤ)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds, ∑ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) :
    (∑ layer : AtomLayer M.data.layers.bounds, (removed layer).card) ≤ M.definition71Rho := by
  have bound := budget.trans (sum_exact_cluster_rank_le_definition71Rho M)
  exact_mod_cast bound

end

end Boltzmann.Molecule.ActualLayerRecollisionBudget
