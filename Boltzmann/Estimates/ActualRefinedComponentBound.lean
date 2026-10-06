module

public import Boltzmann.Estimates.ActualComponentClusterRank
public import Boltzmann.Estimates.ActualTerminalClusterBudget
public import Boltzmann.Molecule.Section10.ExactStructuralConsequences

/-!
# Actual regular-source component bound after layer refinement

Proposition 12.9(1)--(2): construct the legal O-deletion prefix once,
retain its original recollision deletion budget and original physical
labels, and bound EVERY complete component of the actual temporal cut
by the original Gamma. The original regular source supplies the forest
and each cluster cap through Definition 3.20 and Proposition 10.4.

This is not the remaining thin-layer assignment or exception counting.
Fullness is the original full-molecule input; it is not inferred from
the bare regular representative predicate. No error top-layer cap is
silently asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Actual regular-source application of the component-rank identity and
terminal cluster bound. Target, trace, labels, forest and Gamma bound are
produced together; no target budget or successful refinement is assumed. -/
theorem exists_actualRefinedLayer_componentRecollision_le_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (layer : AtomLayer M.data.layers.bounds) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsExactLayerRefining layer ∧ N.data.IsFull ∧
      N.data.ExactLayerClusterGraphIsForest N.wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      (trace.stepCount : ℤ) ≤ M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line,
        N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation
          component ≤ (parameters.recollisionCap : ℤ) := by
  classical
  have forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    member.2.2.2.2.2.1.1 layer
  obtain ⟨target, trace, refines, targetFull, targetForest, count, _, clusterBound⟩ :=
    M.data.exists_actualExactLayerRefiningPrefix_clusterSum_bounded M.wellFormed
      full layer forest (parameters.recollisionCap : ℤ) (Int.natCast_nonneg _)
      (member.section10_cluster_recollision_le layer)
  let N : LabeledMolecule :=
    { data := target
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
  refine ⟨N, trace, refines, targetFull, targetForest, count, ?_, ?_⟩
  · intro line
    change M.labels (trace.lineEquiv.symm (trace.lineEquiv line)) = M.labels line
    rw [Equiv.symm_apply_apply]
  · intro component
    obtain ⟨original, rfl⟩ :=
      (layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).surjective
        component
    rw [layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest N
      (AtomLayer.cast trace.bounds_eq layer) targetForest original]
    exact clusterBound original

end

end Boltzmann.HardSphere
