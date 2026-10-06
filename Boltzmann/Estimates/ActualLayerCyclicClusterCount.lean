module

public import Boltzmann.Estimates.ActualLayerRecollisionBudget

/-!
# The original physical layer's actual cyclic-cluster count

Proposition 12.9, proof Part 2: each cyclic cluster contributes at least
one to the original layer's recollision number. Count the literal exact
line-based clusters with positive integral rank, bound their indicators
by their nonnegative ranks, and use the existing original-layer rank-sum
bound. C-empty occurring-line clusters remain in the indexing carrier.

This is the numerical input to the actual prefix deletion-count argument,
not that prefix argument itself. No forest, fullness, or target budget
is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerRecollisionBudget

open scoped BigOperators

noncomputable section

/-- The literal number of original exact positive-rank clusters is at
most the SAME original physical layer's recollision number. -/
theorem card_positive_exact_clusters_le_original_layer_recollision
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    (((Finset.univ : Finset (data.ExactLayerCluster layer)).filter fun cluster =>
      0 < data.exactLayerClusterRecollisionNumber h layer cluster).card : ℤ) ≤
      data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) := by
  classical
  calc
    _ = ∑ cluster : data.ExactLayerCluster layer,
        if 0 < data.exactLayerClusterRecollisionNumber h layer cluster then
          (1 : ℤ) else 0 := Finset.natCast_card_filter _ _
    _ ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber h layer cluster := by
      apply Finset.sum_le_sum
      intro cluster _
      by_cases positive : 0 < data.exactLayerClusterRecollisionNumber h layer cluster
      · rw [ite_eq_left positive]
        omega
      · rw [ite_eq_right positive]
        exact data.exactLayerClusterRecollisionNumber_nonneg h layer cluster
    _ ≤ _ := sum_exact_cluster_rank_le_original_layer_recollision data h layer

end

end Boltzmann.Molecule.ActualLayerRecollisionBudget
