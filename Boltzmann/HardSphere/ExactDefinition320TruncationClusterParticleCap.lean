module

public import Boltzmann.HardSphere.ExactDefinition320FTruncationErrorRootFiberFinite

/-!
# Equation (3.7): the whole-layer particle cap bounds every cluster

Locked source: arXiv:2408.07818v3, Definition 3.20(4) and equation (3.7),
printed page 32.

Equation (3.7) bounds the whole top layer of an `F^{trc.err}` molecule:
`|M_ℓ|_p ≤ 3Λ_ℓ` and `ρ(M_ℓ) ≤ 2Γ`.  The corrected finiteness result for that
family was proved under a per-cluster reading, with the same two caps
imposed on every cluster of the top layer.  This file discharges the
particle half of that reading: every cluster's particle number is at most the
number of lines occurring at the layer, so the literal (3.7) bound implies
the per-cluster particle bound.

The recollision half, that every top cluster's recollision number is at most
the whole-layer recollision number when the layer is connected and has only
C-atoms, needs the identification of the cluster bond multigraph with a bond
component of the layer and is not proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

/-- A cluster's particle number is at most the number of lines occurring at
its layer. -/
theorem exactLayerClusterParticleNumber_le_card_linesOccurringAt
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterParticleNumber layer cluster ≤
      (data.layers.linesOccurringAt layer).card := by
  unfold exactLayerClusterParticleNumber
  calc (data.exactLayerClusterLines layer cluster).card
      ≤ Fintype.card (data.ExactLayerLine layer) := Finset.card_le_univ _
    _ = (data.layers.linesOccurringAt layer).card := by
        rw [Fintype.card_congr (Equiv.refl (data.ExactLayerLine layer))]
        exact Fintype.card_coe _

/-- **The particle half of the per-cluster reading of (3.7).**  The literal
whole-layer bound `|M_ℓ|_p ≤ 3Λ_ℓ` bounds every top cluster. -/
theorem definition320TruncationTopClause_clusterParticleNumber_le
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed)
    (hclause : Definition320TruncationTopClause parameters data h)
    (cluster : data.ExactLayerCluster data.layers.bounds.top) :
    data.exactLayerClusterParticleNumber data.layers.bounds.top cluster ≤
      3 * parameters.clusterCap parameters.ell :=
  (data.exactLayerClusterParticleNumber_le_card_linesOccurringAt _ cluster).trans
    hclause.2.2.1

end MoleculeData

end Boltzmann.Molecule
