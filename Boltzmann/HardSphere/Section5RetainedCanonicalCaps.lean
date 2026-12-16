module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBody

/-!
# Static caps of the actual retained all-O terminal molecule

The old restricted-cluster isomorphism and original complete-component
line-graph readers transfer the original particle and recollision caps.
No trajectory or supported input is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

/-- Bounds on the literal canonical cluster graphs bound the entire
all-O terminal graph, including isolated particle lines. -/
theorem canonicalDeleted_componentCaps_of_reconstructedBounds
    {ell Lambda Gamma : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ cluster : Definition57ExactCluster M.molecule,
      Fintype.card (definition57ExactClusterReconstructionData M deleted cluster).incidence.Line ≤ Lambda ∧
      ((definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCollisionGraph
        (definition57ExactClusterReconstructionData_wellFormed M deleted cluster).atomsHaveTwoBottomPorts).circuitRank ≤
          (Gamma : ℤ)) :
    (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma := by
  intro line
  let component := deleted.target.incidence.moleculeComponentOfLine deleted.wellFormed.lineEndWellFormed line
  let cluster := deleted.deletion.terminalComponentEquiv.symm component
  have named : definition57ExactClusterTargetComponent M deleted cluster = component :=
    deleted.deletion.terminalComponentEquiv.apply_symm_apply component
  let restriction := definition57ExactClusterReconstructionData_realization M deleted cluster
  have size := Fintype.card_congr restriction.lineEquivComponentVertex
  have rank := restriction.lineCollisionGraph_circuitRank_eq_component
  change Fintype.card (definition57ExactClusterReconstructionData M deleted cluster).incidence.Line =
    Fintype.card ((deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).ComponentVertex
      (deleted.target.incidence.lineCollisionComponentOfMoleculeComponent deleted.wellFormed.atomsHaveTwoBottomPorts
        (definition57ExactClusterTargetComponent M deleted cluster))) at size
  change ((definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCollisionGraph
    (definition57ExactClusterReconstructionData_wellFormed M deleted cluster).atomsHaveTwoBottomPorts).circuitRank =
    ((deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).componentSubgraph
      (deleted.target.incidence.lineCollisionComponentOfMoleculeComponent deleted.wellFormed.atomsHaveTwoBottomPorts
        (definition57ExactClusterTargetComponent M deleted cluster))).circuitRank at rank
  rw [named] at size rank
  have owner := (deleted.target.incidence.componentOf_eq_lineCollisionComponent_iff
    deleted.wellFormed.linePathWellFormed deleted.wellFormed.atomsHaveTwoTopPorts
    deleted.wellFormed.atomsHaveTwoBottomPorts component line).mpr rfl
  rw [← owner] at size rank
  exact ⟨size ▸ (bounds cluster).1, rank ▸ (bounds cluster).2⟩

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The actual retained deletion's complete component caps follow from
the original bounded base through the published restricted-cluster map. -/
theorem retainedCanonical_deleted_componentCaps :
    ((retainedCanonicalDeletion split).target.incidence.lineCollisionGraph
      (retainedCanonicalDeletion split).wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
        parameters.Lambda parameters.Gamma := by
  apply canonicalDeleted_componentCaps_of_reconstructedBounds (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split)
  intro cluster
  let original := restrictedActualCluster (sourceOriginalOneLayer split)
    (split.trace.targetRetainedComponents s_le_N) cluster
  let restriction := definition57ExactClusterReconstructionData_realization (sourceOriginalOneLayer split)
    split.trace.allODeletedCMolecule original
  let comparison := lineGraphIso
    (definition57ExactClusterReconstructionData_wellFormed (retainedCanonicalOneLayer split)
      (retainedCanonicalDeletion split) cluster)
    (definition57ExactClusterReconstructionData_wellFormed (sourceOriginalOneLayer split)
      split.trace.allODeletedCMolecule original)
    (restrictedActualClusterDataIso (sourceOriginalOneLayer split)
      (split.trace.targetRetainedComponents s_le_N) split.trace.allODeletedCMolecule
      (retainedCanonicalDeletion split) cluster)
  let component := definition57ExactClusterTargetComponent (sourceOriginalOneLayer split)
    split.trace.allODeletedCMolecule original
  have bounded := split.source.1.allComponentsBounded component
  have size := Fintype.card_congr (comparison.vertexEquiv.trans restriction.lineEquivComponentVertex)
  have rank := comparison.circuitRank_eq.trans restriction.lineCollisionGraph_circuitRank_eq_component
  erw [(definition510Equation525PhysicalUnderlyingBase split.source.1).1.wellFormed.moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card,
    (definition510Equation525PhysicalUnderlyingBase split.source.1).1.wellFormed.moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank] at bounded
  exact ⟨size ▸ bounded.1, rank ▸ bounded.2⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
