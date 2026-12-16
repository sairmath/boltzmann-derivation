module

public import Boltzmann.Estimates.ActualGivenTerminalBlockCap
public import Boltzmann.Molecule.ActualPrefixClusterCap
public import Boltzmann.Estimates.ActualOffLayerPrefixCap
public import Boltzmann.Estimates.ActualFiniteLayerRefinement

/-!
# Component caps on the SAME completed finite-layer target

Definition 12.8 / Proposition 12.9, proof Parts 1--3, printed137--139.
Use the literal completed-block factorization already produced in C885.
Each block receives the ORIGINAL cluster cap via arbitrary-prefix rank
preservation. Its own terminal separation gives its own component cap;
every later different-layer block preserves that cap. No new target,
successful run, intermediate cap or final cap is assumed.

This supplies the missing simultaneous cap input to the existing thin-index
construction. The thin indices, original per-layer exception bounds and
full P12.9/P12.18 remain separate. All occurring empty components remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private def c2653_cap (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (Gamma : ℤ) : Prop :=
  ∀ component : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent,
    (data.layerCutMoleculeData wf layer).incidence.moleculeComponentRecollisionNumber
      (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation component ≤ Gamma

private theorem c2653_cast_trans {first middle last : LayerBounds}
    (before : first = middle) (after : middle = last) (layer : AtomLayer first) :
    AtomLayer.cast after (AtomLayer.cast before layer) =
      AtomLayer.cast (before.trans after) layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2653_off_list {bounds : LayerBounds} (layers : List (AtomLayer bounds)) :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers →
      ∀ (query : AtomLayer bounds), query ∉ layers → ∀ (Gamma : ℤ),
        c2653_cap source trace.source_wellFormed (AtomLayer.cast boundsEq query) Gamma →
        c2653_cap target trace.target_wellFormed
          (AtomLayer.cast (boundsEq.trans trace.bounds_eq) query) Gamma := by
  induction layers with
  | nil =>
      intro source target trace boundsEq completed query _ Gamma cap
      cases trace with
      | done _ _ => exact cap
      | step first rest =>
          change rest.stepCount + 1 = 0 at completed
          omega
  | cons layer layers ih =>
      intro source target trace boundsEq completed query absent Gamma cap
      obtain ⟨middle, block, rest, same, refining, _, remaining⟩ := completed
      subst trace
      have different : AtomLayer.cast boundsEq layer ≠ AtomLayer.cast boundsEq query := by
        intro equal
        have original : layer = query := by
          apply Subtype.ext
          simpa only [AtomLayer.val_cast] using congrArg Subtype.val equal
        exact absent (List.mem_cons.mpr (Or.inl original.symm))
      have next := block.componentRecollisionNumber_le_of_refining_ne
        (AtomLayer.cast boundsEq layer) (AtomLayer.cast boundsEq query)
        refining different Gamma cap
      have nextCap : c2653_cap middle block.target_wellFormed
          (AtomLayer.cast (boundsEq.trans block.bounds_eq) query) Gamma := by
        exact Eq.mp (congrArg
          (fun layer => c2653_cap middle block.target_wellFormed layer Gamma)
          (c2653_cast_trans boundsEq block.bounds_eq query)) next
      have final := ih rest (boundsEq.trans block.bounds_eq) remaining query
        (fun member => absent (List.mem_cons.mpr (Or.inr member))) Gamma nextCap
      have sameLayer :
          AtomLayer.cast ((boundsEq.trans block.bounds_eq).trans rest.bounds_eq) query =
            AtomLayer.cast (boundsEq.trans
              (ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest).bounds_eq) query := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      simpa only [sameLayer] using final

private theorem c2653_all_caps {bounds : LayerBounds} (layers : List (AtomLayer bounds)) :
    ∀ (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
      (boundsEq : bounds = M.data.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers → layers.Nodup →
      (∀ layer ∈ layers, M.data.ExactLayerClusterGraphIsForest M.wellFormed
        (AtomLayer.cast boundsEq layer)) →
      ∀ (Gamma : ℤ), 0 ≤ Gamma →
      (∀ layer ∈ layers, ∀ cluster : M.data.ExactLayerCluster (AtomLayer.cast boundsEq layer),
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          (AtomLayer.cast boundsEq layer) cluster ≤ Gamma) →
      ∀ layer ∈ layers, c2653_cap N.data N.wellFormed
        (AtomLayer.cast (boundsEq.trans trace.bounds_eq) layer) Gamma := by
  classical
  induction layers with
  | nil =>
      intro M N trace boundsEq completed nodup forests Gamma nonnegative caps query member
      exact False.elim (List.not_mem_nil member)
  | cons layer layers ih =>
      intro M N trace boundsEq completed nodup forests Gamma nonnegative caps query member
      obtain ⟨middle, block, rest, same, refining, terminal, remaining⟩ := completed
      subst trace
      let middleM : LabeledMolecule :=
        { data := middle
          wellFormed := block.target_wellFormed
          labels := ⟨block.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
      have nextForests : ∀ next ∈ layers,
          middle.ExactLayerClusterGraphIsForest middleM.wellFormed
            (AtomLayer.cast (boundsEq.trans block.bounds_eq) next) := by
        intro next present
        have kept := block.exactLayerClusterGraphIsForest_target
          (AtomLayer.cast boundsEq next) (forests next (List.mem_cons.mpr (Or.inr present)))
        simpa only [c2653_cast_trans] using kept
      have nextCaps : ∀ next ∈ layers,
          ∀ cluster : middle.ExactLayerCluster (AtomLayer.cast (boundsEq.trans block.bounds_eq) next),
            middle.exactLayerClusterRecollisionNumber middleM.wellFormed
              (AtomLayer.cast (boundsEq.trans block.bounds_eq) next) cluster ≤ Gamma := by
        intro next present
        have kept := block.exactLayerClusterRecollisionNumber_le_of_originalCap
          (AtomLayer.cast boundsEq next) Gamma (caps next (List.mem_cons.mpr (Or.inr present)))
        exact Eq.mp (congrArg (fun layer => ∀ cluster : middle.ExactLayerCluster layer,
          middle.exactLayerClusterRecollisionNumber middleM.wellFormed layer cluster ≤ Gamma)
          (c2653_cast_trans boundsEq block.bounds_eq next)) kept
      have composeLayer (value : AtomLayer bounds) :
          AtomLayer.cast ((boundsEq.trans block.bounds_eq).trans rest.bounds_eq) value =
            AtomLayer.cast (boundsEq.trans
              (ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest).bounds_eq) value := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      rcases List.mem_cons.mp member with head | tail
      · subst query
        have own := Boltzmann.HardSphere.actualGivenTerminalBlock_componentRecollision_le
          M middleM block (AtomLayer.cast boundsEq layer) refining
          (forests layer (List.mem_cons.mpr (Or.inl rfl))) Gamma nonnegative
          (caps layer (List.mem_cons.mpr (Or.inl rfl))) terminal
        have ownCap : c2653_cap middle middleM.wellFormed
            (AtomLayer.cast (boundsEq.trans block.bounds_eq) layer) Gamma := by
          exact Eq.mp (congrArg
            (fun layer => c2653_cap middle middleM.wellFormed layer Gamma)
            (c2653_cast_trans boundsEq block.bounds_eq layer)) own
        have final := c2653_off_list layers rest (boundsEq.trans block.bounds_eq)
          remaining layer (List.nodup_cons.mp nodup).1 Gamma ownCap
        simpa only [composeLayer] using final
      · have final := ih middleM N rest (boundsEq.trans block.bounds_eq) remaining
          (List.nodup_cons.mp nodup).2 nextForests Gamma nonnegative nextCaps query tail
        simpa only [composeLayer] using final

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
noncomputable section

/-- Every requested ORIGINAL layer has its original component cap on the
SAME final target of the already completed nonrepeating finite refinement.
All intermediate cluster caps and later off-layer component caps are proved
from the original inputs and the literal completed-block factorization. -/
theorem actualCompletedOriginalLayers_componentRecollision_le
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layers : List (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (nodup : layers.Nodup)
    (forests : ∀ layer ∈ layers, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (Gamma : ℤ) (nonnegative : 0 ≤ Gamma)
    (caps : ∀ layer ∈ layers, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ Gamma) :
    ∀ layer ∈ layers,
      ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation
          component ≤ Gamma :=
  c2653_all_caps layers M N trace rfl completed nodup forests Gamma nonnegative caps

/-- On the ORIGINAL regular physical source, construct one completed finite
refinement with original sum-rho budget, unchanged labels, and the original
Gamma cap simultaneously on every requested final actual temporal cut.
No intermediate or final cap, successful trace or target-F premise is supplied.
Original fullness is retained; no error top-layer cap is asserted. -/
theorem exists_actualFiniteLayerRefinement_componentRecollision_le_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (layers : List (AtomLayer M.data.layers.bounds))
    (nodup : layers.Nodup) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl layers ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (layers.map fun layer => M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).sum ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∀ layer ∈ layers,
        ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
          (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
            (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation
            component ≤ (parameters.recollisionCap : ℤ) := by
  classical
  have forests : ∀ layer ∈ layers,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer := by
    intro layer _
    exact member.2.2.2.2.2.1.1 layer
  obtain ⟨target, trace, completed, targetFull, count⟩ :=
    M.data.exists_actualFiniteLayerRefinement_bounded M.wellFormed full layers nodup forests
  let N : LabeledMolecule :=
    { data := target
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans M.labels.toEmbedding⟩ }
  refine ⟨N, trace, completed, targetFull, count, ?_, ?_⟩
  · intro line
    change M.labels (trace.lineEquiv.symm (trace.lineEquiv line)) = M.labels line
    rw [Equiv.symm_apply_apply]
  · exact actualCompletedOriginalLayers_componentRecollision_le M N trace layers completed
      nodup forests (parameters.recollisionCap : ℤ) (Int.natCast_nonneg _)
      (fun layer _ => member.section10_cluster_recollision_le layer)

end
end Boltzmann.HardSphere
