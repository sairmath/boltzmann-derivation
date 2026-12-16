module

public import Boltzmann.HardSphere.AllODeletionRestrictedTerminalComponentPhysicalIso
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader

/-!
# Exact original-cluster identification of the terminal restriction

The component obtained by transporting one independently deleted local
cluster and flattening the global terminal restriction is exactly the
terminal component of its ORIGINAL ambient deleted cluster. The proof uses
an actual line representative and the already proved line-owner squares,
not an unproved raw-edge normal-form coherence assertion.

The resulting physical isomorphism compares the two actual singleton
terminal restrictions, retaining all molecule fields and inherited labels.
No nonempty-union assumption is added: a line representative is selected
only when a genuine deleted cluster has already been supplied. Source-edge
ancestry and prescribed-flow compatibility are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere ComponentRestrictionConstruction Classical

noncomputable section

/-- Every actual deleted cluster is the owner of an actual particle line,
including a cluster consisting of a single atom-free line. -/
theorem LabeledMolecule.exists_line_deletedClusterOfLine
    (source : LabeledMolecule) (cluster : source.data.incidence.DeletedCluster) :
    ∃ line : source.data.incidence.Line,
      source.data.incidence.deletedClusterOfLine
        source.wellFormed.lineEndWellFormed line = cluster := by
  obtain ⟨edge, rfl⟩ := Quotient.exists_rep cluster
  exact ⟨source.data.incidence.lineOfEdge edge,
    (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner source
      (source.data.incidence.lineOfEdge edge) edge rfl).symm⟩

namespace AllODeletion

/-- Original deleted clusters correspond to complete components of this
supplied chain's actual terminal C-molecule. -/
def terminalComponentEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.DeletedCluster ≃ target.incidence.MoleculeComponent :=
  (definition57AllODeletionClusterEquiv deletion).trans
    deletion.target_isCMolecule.deletedClusterEquivMoleculeComponent

/-- The actual terminal component of a source line's cluster is the owner
of the same line transported by the actual deletion. -/
theorem terminalComponentEquiv_deletedClusterOfLine {source target : MoleculeData}
    (deletion : AllODeletion source target) (line : source.incidence.Line) :
    deletion.terminalComponentEquiv
        (source.incidence.deletedClusterOfLine
          deletion.source_wellFormed.lineEndWellFormed line) =
      target.incidence.moleculeComponentOfLine
        deletion.target_wellFormed.lineEndWellFormed (deletion.lineEquiv line) := by
  change target.incidence.deletedClusterToMoleculeComponent
    (definition57AllODeletionClusterEquiv deletion
      (source.incidence.deletedClusterOfEdge
        (deletion.source_wellFormed.lineEndWellFormed.bottomEndOf line).1)) = _
  rw [← definition57AllODeletion_deletedClusterOfEdge_map deletion]
  rw [← definition57AllODeletion_bottomEndOf_map deletion
    deletion.source_wellFormed deletion.target_wellFormed line]
  rfl

variable (source : LabeledMolecule) {target localTarget : MoleculeData}
    (deletion : AllODeletion source.data target)
    (components : Finset source.data.incidence.MoleculeComponent)
    (localDeletion : AllODeletion
      (canonicalComponentRestrictionLabeledMolecule source components).data localTarget)
    (cluster : (canonicalComponentRestrictionLabeledMolecule source components
      ).data.incidence.DeletedCluster)

/-- The mapped-and-flattened singleton is EXACTLY the terminal component
of the actual original ambient cluster selected by the source restriction. -/
theorem restrictedTerminalComponentSet_singleton_deletedCluster :
    restrictedTerminalComponentSet source deletion components localDeletion
        {localDeletion.terminalComponentEquiv cluster} =
      {deletion.terminalComponentEquiv
        ((canonicalComponentRestrictionRealization source.wellFormed components
          ).deletedClusterEquivSelectedSource cluster).1} := by
  let restriction := canonicalComponentRestrictionRealization source.wellFormed components
  let localSource := canonicalComponentRestrictionLabeledMolecule source components
  let outerIso := restrictedPhysicalNormalFormComparison source deletion components localDeletion
  obtain ⟨line, hline⟩ := localSource.exists_line_deletedClusterOfLine cluster
  have hdecoded :
      (restriction.deletedClusterEquivSelectedSource
        (localSource.data.incidence.deletedClusterOfLine
          localSource.wellFormed.lineEndWellFormed line)).1 =
      source.data.incidence.deletedClusterOfLine source.wellFormed.lineEndWellFormed
        (restriction.lineEquiv.symm line).1 := by
    have hmap := congrArg (fun selected :
        ComponentRestrictionDeletedCluster source.data components => selected.1)
      (restriction.deletedClusterEquivSelectedSource_lineEquiv
        (restriction.lineEquiv.symm line))
    simpa only [Equiv.apply_symm_apply] using hmap
  rw [← hline]
  let terminalRestriction := canonicalComponentRestrictionRealization deletion.target_wellFormed
    (deletion.selectedComponentSet components)
  let terminalMap : localTarget.incidence.MoleculeComponent ≃
      (componentRestrictionData target deletion.target_wellFormed
        (deletion.selectedComponentSet components)).incidence.MoleculeComponent :=
    outerIso.exactComponentEquiv
  let decode : (componentRestrictionData target deletion.target_wellFormed
      (deletion.selectedComponentSet components)).incidence.MoleculeComponent ↪
      target.incidence.MoleculeComponent :=
    ⟨fun component => (terminalRestriction.moleculeComponentEquivSelectedSource component).1,
      fun _ _ heq => terminalRestriction.moleculeComponentEquivSelectedSource.injective
        (Subtype.ext heq)⟩
  change Finset.map decode
      (({(localDeletion.terminalComponentEquiv
        (localSource.data.incidence.deletedClusterOfLine
          localSource.wellFormed.lineEndWellFormed line))} :
          Finset localTarget.incidence.MoleculeComponent).map
        terminalMap.toEmbedding) = _
  rw [Finset.map_singleton, Finset.map_singleton]
  apply congrArg (fun component : target.incidence.MoleculeComponent =>
    ({component} : Finset target.incidence.MoleculeComponent))
  calc
    decode (terminalMap (localDeletion.terminalComponentEquiv
        (localSource.data.incidence.deletedClusterOfLine
          localSource.wellFormed.lineEndWellFormed line))) =
        decode (terminalMap (localTarget.incidence.moleculeComponentOfLine
          localDeletion.target_wellFormed.lineEndWellFormed (localDeletion.lineEquiv line))) :=
      congrArg (fun component => decode (terminalMap component))
        (localDeletion.terminalComponentEquiv_deletedClusterOfLine line)
    _ = decode ((componentRestrictionData target deletion.target_wellFormed
          (deletion.selectedComponentSet components)).incidence.moleculeComponentOfLine
        terminalRestriction.targetWellFormed.lineEndWellFormed
        (outerIso.dataIso.incidenceIso.lineEquiv (localDeletion.lineEquiv line))) :=
      congrArg decode (outerIso.exactComponentEquiv_componentOfLine (localDeletion.lineEquiv line))
    _ = target.incidence.moleculeComponentOfLine deletion.target_wellFormed.lineEndWellFormed
        (terminalRestriction.lineEquiv.symm
          (outerIso.dataIso.incidenceIso.lineEquiv (localDeletion.lineEquiv line))).1 :=
      terminalRestriction.moleculeComponentEquivSelectedSource_moleculeComponentOfLine _
    _ = target.incidence.moleculeComponentOfLine deletion.target_wellFormed.lineEndWellFormed
        (deletion.lineEquiv (restriction.lineEquiv.symm line).1) :=
      congrArg (target.incidence.moleculeComponentOfLine deletion.target_wellFormed.lineEndWellFormed)
        (deletion.restrictedNormalFormComparison_line_source components localDeletion line)
    _ = deletion.terminalComponentEquiv
        (source.data.incidence.deletedClusterOfLine source.wellFormed.lineEndWellFormed
          (restriction.lineEquiv.symm line).1) :=
      (deletion.terminalComponentEquiv_deletedClusterOfLine (restriction.lineEquiv.symm line).1).symm
    _ = _ := congrArg deletion.terminalComponentEquiv hdecoded.symm

/-- Full physical comparison of the two corresponding ACTUAL terminal
cluster restrictions. The target singleton is identified by the preceding
proved original-cluster equality, not stipulated as a new hypothesis. -/
def restrictedClusterPhysicalIso :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        (physicalLabeledTarget
          (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
        {localDeletion.terminalComponentEquiv cluster})
      (canonicalComponentRestrictionLabeledMolecule
        (physicalLabeledTarget source deletion)
        {deletion.terminalComponentEquiv
          ((canonicalComponentRestrictionRealization source.wellFormed components
            ).deletedClusterEquivSelectedSource cluster).1}) := by
  have iso := restrictedTerminalComponentPhysicalIso source deletion components localDeletion
    {localDeletion.terminalComponentEquiv cluster}
  rw [restrictedTerminalComponentSet_singleton_deletedCluster] at iso
  exact iso

/-- The identified cluster comparison preserves the literal original
source line after both actual terminal restrictions and deletion maps.
Injectivity of the ORIGINAL physical labels reflects the identity. -/
theorem restrictedClusterPhysicalIso_line_source
    (line : (canonicalComponentRestrictionLabeledMolecule
      (physicalLabeledTarget
        (canonicalComponentRestrictionLabeledMolecule source components) localDeletion)
      {localDeletion.terminalComponentEquiv cluster}).data.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      {deletion.terminalComponentEquiv
        ((canonicalComponentRestrictionRealization source.wellFormed components
          ).deletedClusterEquivSelectedSource cluster).1}).lineEquiv.symm
      ((restrictedClusterPhysicalIso source deletion components localDeletion cluster
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      deletion.lineEquiv
        ((canonicalComponentRestrictionRealization source.wellFormed components).lineEquiv.symm
          (localDeletion.lineEquiv.symm
            ((canonicalComponentRestrictionRealization localDeletion.target_wellFormed
              {localDeletion.terminalComponentEquiv cluster}).lineEquiv.symm line).1)).1 := by
  apply deletion.lineEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply source.labels.injective
  exact (restrictedClusterPhysicalIso source deletion components localDeletion cluster
    ).label_map line

end AllODeletion

end

end Boltzmann.Molecule
