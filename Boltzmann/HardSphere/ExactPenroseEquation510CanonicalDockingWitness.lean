module

public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.ComponentRestrictionNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation510UniformFactorNaturality

/-!
# The canonical docking witness

Discharging the cluster and joined-pair docking families at the
canonical carrier boundary family reduces to the compatibility of the
per-molecule all-O-deletion choices with each relabeling.  This module
names that premise: a line-coherent all-O normal-form witness for the
two selected deletions — an instance of the recorded confluence
criterion `AllODeletionIsoNormalFormCriterion`.

The coherence of its component action with the relabeling's cluster
assignment is derived from the witness's line law.  Every exact cluster
has an edge representative, deletion transports both its cluster owner
and its particle line, and complete components are determined by those
particle lines.  Thus no independent component-coherence premise is
needed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

/-- The all-O-deleted target as a labeled molecule, carrying the source
molecule's labels along the deletion chain.  Only the carrier and
well-formedness enter the data-level restriction transport; the labels
make the packaging a labeled molecule so the pulled-relabeling adapters
apply. -/
def definition57ExactGlobalDeletionLabeledTarget
    (M : Definition57OneLayerMolecule ell)
    (globalDeletion : AllODeletedCMolecule M.molecule.data) :
    LabeledMolecule where
  data := globalDeletion.target
  wellFormed := globalDeletion.wellFormed
  labels := ⟨globalDeletion.deletion.lineEquiv.symm.toEmbedding.trans
    M.molecule.labels.toEmbedding⟩

/-- The canonical-family docking premise for one relabeling: a
line-coherent normal-form witness for the two selected global deletions.
Its component action is derived below from the stored line law. -/
structure Definition57ExactCanonicalDockingWitness
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) where
  normalForm : AllODeletionIsoNormalFormWitness relabeling.dataIso
    (globalDeletion source).deletion (globalDeletion target).deletion

set_option maxHeartbeats 1000000 in
/-- The terminal component selected by a transported exact cluster is the
image, under the normal-form terminal isomorphism, of the component selected
by the source cluster.  This follows from the stored line law and the exact
cluster and line naturality of the two deletion chains. -/
theorem Definition57ExactCanonicalDockingWitness.component_coherence
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    (globalDeletion
        target).isCMolecule.deletedClusterEquivMoleculeComponent
        (definition57AllODeletionClusterEquiv
          (globalDeletion target).deletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)) =
      witness.normalForm.targetIso.incidenceIso.moleculeComponentEquiv
        ((globalDeletion
          source).isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            (globalDeletion source).deletion cluster)) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  let sourceLine := source.molecule.data.incidence.lineOfEdge edge
  let targetSourceEdge := relabeling.dataIso.incidenceIso.edgeEquiv edge
  let sourceTargetEdge :=
    definition57AllODeletionEdgeMap (globalDeletion source).deletion edge
  let targetTargetEdge :=
    definition57AllODeletionEdgeMap (globalDeletion target).deletion
      targetSourceEdge
  have hsourceOwner :
      (globalDeletion source).target.incidence.lineOfEdge sourceTargetEdge =
        (globalDeletion source).deletion.lineEquiv sourceLine := by
    exact definition57AllODeletion_lineOfEdge_map
      (globalDeletion source).deletion edge
  have htargetSourceOwner :
      target.molecule.data.incidence.lineOfEdge targetSourceEdge =
        relabeling.dataIso.incidenceIso.lineEquiv sourceLine := by
    exact relabeling.dataIso.incidenceIso.lineOfEdge_map edge
  have htargetOwner :
      (globalDeletion target).target.incidence.lineOfEdge targetTargetEdge =
        (globalDeletion target).deletion.lineEquiv
          (relabeling.dataIso.incidenceIso.lineEquiv sourceLine) := by
    calc
      (globalDeletion target).target.incidence.lineOfEdge targetTargetEdge =
          (globalDeletion target).deletion.lineEquiv
            (target.molecule.data.incidence.lineOfEdge targetSourceEdge) :=
        definition57AllODeletion_lineOfEdge_map
          (globalDeletion target).deletion targetSourceEdge
      _ = (globalDeletion target).deletion.lineEquiv
            (relabeling.dataIso.incidenceIso.lineEquiv sourceLine) := by
        rw [htargetSourceOwner]
  have hsourceComponent :
      (globalDeletion source).isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            (globalDeletion source).deletion
            (source.molecule.data.incidence.deletedClusterOfEdge edge)) =
        (globalDeletion source).target.incidence.moleculeComponentOfLine
          (globalDeletion source).wellFormed.lineEndWellFormed
          ((globalDeletion source).deletion.lineEquiv sourceLine) := by
    rw [← definition57AllODeletion_deletedClusterOfEdge_map
      (globalDeletion source).deletion edge]
    change (globalDeletion source).target.incidence.moleculeComponentOfEdge
        sourceTargetEdge = _
    exact (globalDeletion source).target.incidence
      |>.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        (globalDeletion source).wellFormed.linePathWellFormed
        ((globalDeletion source).deletion.lineEquiv sourceLine)
        sourceTargetEdge hsourceOwner
  have htargetComponent :
      (globalDeletion target).isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            (globalDeletion target).deletion
            (relabeling.dataIso.incidenceIso.deletedClusterEquiv
              (source.molecule.data.incidence.deletedClusterOfEdge edge))) =
        (globalDeletion target).target.incidence.moleculeComponentOfLine
          (globalDeletion target).wellFormed.lineEndWellFormed
          ((globalDeletion target).deletion.lineEquiv
            (relabeling.dataIso.incidenceIso.lineEquiv sourceLine)) := by
    rw [relabeling.dataIso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    rw [← definition57AllODeletion_deletedClusterOfEdge_map
      (globalDeletion target).deletion targetSourceEdge]
    change (globalDeletion target).target.incidence.moleculeComponentOfEdge
        targetTargetEdge = _
    exact (globalDeletion target).target.incidence
      |>.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        (globalDeletion target).wellFormed.linePathWellFormed
        ((globalDeletion target).deletion.lineEquiv
          (relabeling.dataIso.incidenceIso.lineEquiv sourceLine))
        targetTargetEdge htargetOwner
  change
    (globalDeletion
        target).isCMolecule.deletedClusterEquivMoleculeComponent
        (definition57AllODeletionClusterEquiv
          (globalDeletion target).deletion
          (relabeling.dataIso.incidenceIso.deletedClusterEquiv
            (source.molecule.data.incidence.deletedClusterOfEdge edge))) =
      witness.normalForm.targetIso.incidenceIso.moleculeComponentEquiv
        ((globalDeletion
          source).isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            (globalDeletion source).deletion
            (source.molecule.data.incidence.deletedClusterOfEdge edge)))
  rw [htargetComponent, hsourceComponent]
  have hends :
      witness.normalForm.targetIso.incidenceIso.lineEndWellFormed
          (globalDeletion source).wellFormed.lineEndWellFormed =
        (globalDeletion target).wellFormed.lineEndWellFormed :=
    Subsingleton.elim _ _
  have hcomponent :=
    witness.normalForm.targetIso.incidenceIso
      |>.moleculeComponentEquiv_componentOfLine
        (globalDeletion source).wellFormed.lineEndWellFormed
        ((globalDeletion source).deletion.lineEquiv sourceLine)
  rw [hends] at hcomponent
  rw [hcomponent]
  exact congrArg
    ((globalDeletion target).target.incidence.moleculeComponentOfLine
      (globalDeletion target).wellFormed.lineEndWellFormed)
    (witness.normalForm.lineEquiv_map sourceLine).symm

/-- The packaged target's carrier is the deletion target. -/
@[simp]
theorem definition57ExactGlobalDeletionLabeledTarget_data
    (M : Definition57OneLayerMolecule ell)
    (globalDeletion : AllODeletedCMolecule M.molecule.data) :
    (definition57ExactGlobalDeletionLabeledTarget M
      globalDeletion).data = globalDeletion.target :=
  rfl

/-- Rewrite the target of a molecule-data isomorphism along an equality
of carriers. -/
def moleculeDataIsoCastTarget {A B B' : MoleculeData} (h : B = B')
    (iso : MoleculeDataIso A B) : MoleculeDataIso A B' :=
  h ▸ iso

/-- Rewrite the source of a molecule-data isomorphism along an equality
of carriers. -/
def moleculeDataIsoCastSource {A A' B : MoleculeData} (h : A = A')
    (iso : MoleculeDataIso A B) : MoleculeDataIso A' B :=
  h ▸ iso

set_option maxHeartbeats 1000000 in
/-- The docking isomorphism between the reconstructed cluster carriers:
the pulled-adapter restriction transport of the witness's target
isomorphism, with the derived component-coherence theorem aligning the two
selected components. -/
noncomputable def Definition57ExactCanonicalDockingWitness.reconstructionDataIso
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    MoleculeDataIso
      (definition57ExactClusterReconstructionData source
        (globalDeletion source) cluster)
      (definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)) :=
  moleculeDataIsoCastTarget
    (congrArg
      (componentRestrictionData (globalDeletion target).target
        (globalDeletion target).wellFormed)
      ((Finset.map_singleton
        (PhysicalLabeledMoleculeIso.exactComponentEquiv
          (MoleculeDataIso.toPulledPhysicalIso
            (definition57ExactGlobalDeletionLabeledTarget source
              (globalDeletion source))
            (globalDeletion target).wellFormed
            (moleculeDataIsoCastSource
              (definition57ExactGlobalDeletionLabeledTarget_data source
                (globalDeletion source)).symm
              witness.normalForm.targetIso))).toEmbedding
        (definition57ExactClusterTargetComponent source
          (globalDeletion source) cluster)).trans
      (by
        exact congrArg Singleton.singleton
          (witness.component_coherence cluster).symm)))
    ((MoleculeDataIso.toPulledPhysicalIso
      (definition57ExactGlobalDeletionLabeledTarget source
        (globalDeletion source))
      (globalDeletion target).wellFormed
      (moleculeDataIsoCastSource
        (definition57ExactGlobalDeletionLabeledTarget_data source
          (globalDeletion source)).symm
        witness.normalForm.targetIso)).componentRestrictionDataIso
      {definition57ExactClusterTargetComponent source
        (globalDeletion source) cluster})

end

end Boltzmann.HardSphere
