module

public import Boltzmann.HardSphere.AllODeletionRestrictedClusterIdentification
public import Boltzmann.HardSphere.AllODeletionRestrictedEdgeNaturality
public import Boltzmann.HardSphere.AllODeletionRestrictedTerminalComponentEdgeReader

/-!
# Raw-edge ancestry for the existing actual cluster comparison

The existing cluster comparison retargets the existing restricted terminal
comparison along the proved equality of its mapped-and-flattened singleton
with the terminal component of the original ambient deleted cluster.
Equality elimination proves that this retargeting leaves the decoded
ambient raw edge unchanged. No replacement isomorphism is selected.

Consequently the SAME cluster comparison has both the unconditional terminal
edge reader and the source-ancestry reader for a specified genuine local
forward-deletion image. The latter does not use an inverse raw-edge map:
distinct source edges can have the same complete-deletion image.

All original component sets, supplied complete deletion chains and actual
cluster maps are retained. No dynamics, interaction, or overlap-order
compatibility is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction Boltzmann.HardSphere

noncomputable section

theorem canonicalRestrictionPhysicalIso_retarget_edge_decode
    {domain ambient : LabeledMolecule}
    {before after : Finset ambient.data.incidence.MoleculeComponent}
    (hset : before = after)
    (iso : PhysicalLabeledMoleculeIso domain
      (canonicalComponentRestrictionLabeledMolecule ambient before))
    (edge : domain.data.incidence.Edge) :
    let retargeted : PhysicalLabeledMoleculeIso domain
        (canonicalComponentRestrictionLabeledMolecule ambient after) := by
      have renamed := iso
      rw [hset] at renamed
      exact renamed
    ((canonicalComponentRestrictionRealization ambient.wellFormed after).edgeEquiv.symm
      (retargeted.dataIso.incidenceIso.edgeEquiv edge)).1 =
      ((canonicalComponentRestrictionRealization ambient.wellFormed before).edgeEquiv.symm
        (iso.dataIso.incidenceIso.edgeEquiv edge)).1 := by
  cases hset
  rfl

namespace AllODeletion

variable (source : LabeledMolecule) {target localTarget : MoleculeData}
    (deletion : AllODeletion source.data target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (canonicalComponentRestrictionLabeledMolecule source components).data localTarget)
    (cluster : (canonicalComponentRestrictionLabeledMolecule source components
      ).data.incidence.DeletedCluster)

/-- Decode the edge of the SAME actual cluster physical isomorphism into
the original global terminal. Its singleton retargeting is justified by
the proved original-cluster identification and changes no raw-edge reader. -/
theorem restrictedClusterPhysicalIso_edge_target
    (edge : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      {localDeletion.terminalComponentEquiv cluster}).data.incidence.Edge) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        {deletion.terminalComponentEquiv
          ((canonicalComponentRestrictionRealization source.wellFormed components
            ).deletedClusterEquivSelectedSource cluster).1}).edgeEquiv.symm
      ((restrictedClusterPhysicalIso source deletion components localDeletion cluster
        ).dataIso.incidenceIso.edgeEquiv edge)).1 =
      ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (deletion.selectedComponentSet components)).edgeEquiv.symm
        ((restrictedPhysicalNormalFormComparison source deletion components localDeletion
          ).dataIso.incidenceIso.edgeEquiv
          ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed
            {localDeletion.terminalComponentEquiv cluster}).edgeEquiv.symm edge).1)).1 := by
  have hset := restrictedTerminalComponentSet_singleton_deletedCluster
    source deletion components localDeletion cluster
  have hretarget := canonicalRestrictionPhysicalIso_retarget_edge_decode
    (ambient := physicalLabeledTarget source deletion) hset
    (restrictedTerminalComponentPhysicalIso source deletion components localDeletion
      {localDeletion.terminalComponentEquiv cluster}) edge
  exact hretarget.trans
    (restrictedTerminalComponentPhysicalIso_edge_target source deletion components localDeletion
      {localDeletion.terminalComponentEquiv cluster} edge)

/-- The SAME original-cluster comparison preserves the global ancestry of
a specified local source edge. The explicit premise identifies only its
actual local forward-deletion image with the retained cluster edge; no
inverse raw-edge map or additional normal-form coherence is assumed. -/
theorem restrictedClusterPhysicalIso_edge_source_of_ancestry
    (sourceEdge : (canonicalComponentRestrictionLabeledMolecule
      source components).data.incidence.Edge)
    (edge : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      {localDeletion.terminalComponentEquiv cluster}).data.incidence.Edge)
    (hancestry :
      ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed
        {localDeletion.terminalComponentEquiv cluster}).edgeEquiv.symm edge).1 =
          definition57AllODeletionEdgeMap localDeletion sourceEdge) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        {deletion.terminalComponentEquiv
          ((canonicalComponentRestrictionRealization source.wellFormed components
            ).deletedClusterEquivSelectedSource cluster).1}).edgeEquiv.symm
      ((restrictedClusterPhysicalIso source deletion components localDeletion cluster
        ).dataIso.incidenceIso.edgeEquiv edge)).1 =
      definition57AllODeletionEdgeMap deletion
        ((canonicalComponentRestrictionRealization source.wellFormed components
          ).edgeEquiv.symm sourceEdge).1 := by
  rw [restrictedClusterPhysicalIso_edge_target, hancestry]
  exact deletion.restrictedNormalFormComparison_source_edge components localDeletion sourceEdge

end AllODeletion

end

end Boltzmann.Molecule
