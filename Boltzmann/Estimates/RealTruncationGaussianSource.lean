module

public import Boltzmann.Molecule.Section10.RealScaleTruncationSource
public import Boltzmann.Estimates.ActualLayerRecollisionBudget

/-!
# Gaussian-feedback inputs from the original exceptional truncation top

The original top contains only C atoms, so its auxiliary cluster graph has
no O edges and is a forest. Each exact cluster's nonnegative rank is bounded
by the full cluster-rank sum, then by the ORIGINAL induced-layer rank.
The printed top cap 2 Gamma therefore supplies every top cluster cap.
Lower-layer source caps remain unchanged. No top root/previous clause,
regular-F membership or analytic estimate is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- A literal all-C layer has an edge-free exact auxiliary cluster graph,
including every C-empty cluster, and hence satisfies the source forest clause. -/
theorem MoleculeData.exactLayerClusterGraphIsForest_of_onlyC
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (onlyC : data.incidence.IsCAtomSet (data.layers.atomsAt layer)) :
    data.ExactLayerClusterGraphIsForest wellFormed layer := by
  letI : IsEmpty (data.LayerOAtom layer) := ⟨by
    intro atom
    have kind := onlyC atom.1.1 ((data.layers.mem_atomsAt layer atom.1.1).mpr atom.2)
    cases kind.symm.trans atom.1.2⟩
  let graph := data.exactLayerAuxiliaryClusterMultigraph wellFormed layer
  apply graph.isForest_of_accountingCertificate
  exact
    { edgeVertex := fun edge => isEmptyElim edge
      componentRoot := graph.componentRepresentative
      edgeVertex_injective := fun edge => isEmptyElim edge
      componentRoot_component := by
        intro component
        change Quotient.mk graph.componentSetoid (Quotient.out component) = component
        exact Quotient.out_eq component
      edgeVertex_ne_componentRoot := fun edge => isEmptyElim edge }

namespace Section10.RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
include source

/-- Original lower forests and the actual all-C top give every auxiliary
forest needed by the existing multilayer Gaussian-feedback construction. -/
theorem auxiliaryForests (layer : AtomLayer M.data.layers.bounds) :
    M.data.ExactLayerClusterGraphIsForest M.wellFormed layer := by
  by_cases earlier : layer.1 < ell.1
  · exact source.forests layer earlier
  · have top : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := AtomLayer.le_upper layer
      have highest := source.highest
      change layer.1 = M.data.layers.bounds.ellHi
      omega
    rw [top]
    exact M.data.exactLayerClusterGraphIsForest_of_onlyC M.wellFormed _ source.topOnlyC

/-- Every exact cluster has the derived uniform cap 2 Gamma. At the top
this follows from its own nonnegative rank and the original total-rank cap. -/
theorem clusterRecollisions_le_twiceGamma (layer : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      ((2 * Gamma : ℕ) : ℤ) := by
  by_cases earlier : layer.1 < ell.1
  · have bound := source.clusterRecollisions layer earlier cluster
    omega
  · have top : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := AtomLayer.le_upper layer
      have highest := source.highest
      change layer.1 = M.data.layers.bounds.ellHi
      omega
    have single : M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        ∑ other : M.data.ExactLayerCluster layer,
          M.data.exactLayerClusterRecollisionNumber M.wellFormed layer other :=
      Finset.single_le_sum
        (fun other _ => M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed layer other)
        (Finset.mem_univ cluster)
    have bound := single.trans
      (ActualLayerRecollisionBudget.sum_exact_cluster_rank_le_original_layer_recollision
        M.data M.wellFormed layer)
    have cap : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer) ≤ ((2 * Gamma : ℕ) : ℤ) := by
      rw [top]
      exact source.topRecollisions
    exact bound.trans cap

end Section10.RealScaleTruncationFClauses
end
end Boltzmann.Molecule
