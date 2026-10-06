module

public import Boltzmann.Estimates.ActualComponentClusterRank

/-!
# The actual component's cyclic-cluster criterion

Definition 12.8 and Proposition 12.9, proof Parts 1--3, printed pages
137--138 of the locked paper. The zero thin layer is assigned precisely
to components without a cyclic original exact cluster. For the SAME
actual temporal cut, the proved per-component rank identity and the
nonnegativity of every actual exact-cluster rank identify this criterion
with positivity of the component's literal recollision number.

This is an exact fiberwise equivalence, not a termwise inference from a
whole-molecule aggregate. The actual auxiliary forest is the original
hypothesis that makes the rank equation valid. Empty components and
zero-rank clusters remain present. It supplies the classification used
by the existing pure thin-index construction on the actual cut; no
zero-layer preservation, full P12.9 or chapter closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The actual cut component is cyclic exactly when its SAME original
physical-layer owner fiber contains a positive exact cluster. -/
theorem layerCut_component_isCyclic_iff_positive_exactCluster
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (component : M.data.ExactLayerComponent layer) :
    (M.layerCut layer).data.incidence.IsCyclic
        (M.layerCut layer).wellFormed.bondOrientation
        ((M.layerCut layer).data.incidence.moleculeComponentAtoms
          (layerCutDefinition57ComponentEquiv M layer component)) ↔
      ∃ cluster ∈ M.data.exactLayerClustersInComponent layer component,
        0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster := by
  classical
  change 0 < (M.layerCut layer).data.incidence.moleculeComponentRecollisionNumber
    (M.layerCut layer).wellFormed.bondOrientation
    (layerCutDefinition57ComponentEquiv M layer component) ↔ _
  rw [layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest
    M layer forest component]
  exact Finset.sum_pos_iff_of_nonneg fun cluster _ =>
    M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed layer cluster

end

end Boltzmann.HardSphere
