module

public import Boltzmann.HardSphere.ExactPenroseEquation510EndpointLocalDocking
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalReconstructionEdgeNaturality

/-!
# Naturality of endpoint-local canonical docking witnesses

A canonical docking witness compares two explicit all-O deletions related by
one order-preserving non-root relabeling.  This module proves the geometric
naturality needed to restrict its normal-form isomorphism to reconstructed
cluster molecules.  It records component, line, label, particle-set, target
edge, deleted-edge, and raw-edge compatibility, then packages the result as
endpoint-local cluster docking data.

Every declaration is indexed only by the supplied source and target deletions,
label bounds, and endpoint boundaries.  No deletion family over all molecules,
bounded coherence, event equivalence, or dynamics premise is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The target deleted component of a transported exact cluster is the
image, under the witness normal-form isomorphism, of the corresponding source
deleted component. -/
theorem Definition57ExactCanonicalDockingWitnessAt.component_coherence
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    targetDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
        (definition57AllODeletionClusterEquiv
          targetDeletion.deletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)) =
      witness.normalForm.targetIso.incidenceIso.moleculeComponentEquiv
        (sourceDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            sourceDeletion.deletion cluster)) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  let sourceLine := source.molecule.data.incidence.lineOfEdge edge
  let targetSourceEdge := relabeling.dataIso.incidenceIso.edgeEquiv edge
  let sourceTargetEdge :=
    definition57AllODeletionEdgeMap sourceDeletion.deletion edge
  let targetTargetEdge :=
    definition57AllODeletionEdgeMap targetDeletion.deletion
      targetSourceEdge
  have hsourceOwner :
      sourceDeletion.target.incidence.lineOfEdge sourceTargetEdge =
        sourceDeletion.deletion.lineEquiv sourceLine := by
    exact definition57AllODeletion_lineOfEdge_map
      sourceDeletion.deletion edge
  have htargetSourceOwner :
      target.molecule.data.incidence.lineOfEdge targetSourceEdge =
        relabeling.dataIso.incidenceIso.lineEquiv sourceLine := by
    exact relabeling.dataIso.incidenceIso.lineOfEdge_map edge
  have htargetOwner :
      targetDeletion.target.incidence.lineOfEdge targetTargetEdge =
        targetDeletion.deletion.lineEquiv
          (relabeling.dataIso.incidenceIso.lineEquiv sourceLine) := by
    calc
      targetDeletion.target.incidence.lineOfEdge targetTargetEdge =
          targetDeletion.deletion.lineEquiv
            (target.molecule.data.incidence.lineOfEdge targetSourceEdge) :=
        definition57AllODeletion_lineOfEdge_map
          targetDeletion.deletion targetSourceEdge
      _ = targetDeletion.deletion.lineEquiv
            (relabeling.dataIso.incidenceIso.lineEquiv sourceLine) := by
        rw [htargetSourceOwner]
  have hsourceComponent :
      sourceDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            sourceDeletion.deletion
            (source.molecule.data.incidence.deletedClusterOfEdge edge)) =
        sourceDeletion.target.incidence.moleculeComponentOfLine
          sourceDeletion.wellFormed.lineEndWellFormed
          (sourceDeletion.deletion.lineEquiv sourceLine) := by
    rw [← definition57AllODeletion_deletedClusterOfEdge_map
      sourceDeletion.deletion edge]
    change sourceDeletion.target.incidence.moleculeComponentOfEdge
        sourceTargetEdge = _
    exact sourceDeletion.target.incidence
      |>.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        sourceDeletion.wellFormed.linePathWellFormed
        (sourceDeletion.deletion.lineEquiv sourceLine)
        sourceTargetEdge hsourceOwner
  have htargetComponent :
      targetDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            targetDeletion.deletion
            (relabeling.dataIso.incidenceIso.deletedClusterEquiv
              (source.molecule.data.incidence.deletedClusterOfEdge edge))) =
        targetDeletion.target.incidence.moleculeComponentOfLine
          targetDeletion.wellFormed.lineEndWellFormed
          (targetDeletion.deletion.lineEquiv
            (relabeling.dataIso.incidenceIso.lineEquiv sourceLine)) := by
    rw [relabeling.dataIso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    rw [← definition57AllODeletion_deletedClusterOfEdge_map
      targetDeletion.deletion targetSourceEdge]
    change targetDeletion.target.incidence.moleculeComponentOfEdge
        targetTargetEdge = _
    exact targetDeletion.target.incidence
      |>.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        targetDeletion.wellFormed.linePathWellFormed
        (targetDeletion.deletion.lineEquiv
          (relabeling.dataIso.incidenceIso.lineEquiv sourceLine))
        targetTargetEdge htargetOwner
  change
    targetDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
        (definition57AllODeletionClusterEquiv
          targetDeletion.deletion
          (relabeling.dataIso.incidenceIso.deletedClusterEquiv
            (source.molecule.data.incidence.deletedClusterOfEdge edge))) =
      witness.normalForm.targetIso.incidenceIso.moleculeComponentEquiv
        (sourceDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            sourceDeletion.deletion
            (source.molecule.data.incidence.deletedClusterOfEdge edge)))
  rw [htargetComponent, hsourceComponent]
  have hends :
      witness.normalForm.targetIso.incidenceIso.lineEndWellFormed
          sourceDeletion.wellFormed.lineEndWellFormed =
        targetDeletion.wellFormed.lineEndWellFormed :=
    Subsingleton.elim _ _
  have hcomponent :=
    witness.normalForm.targetIso.incidenceIso
      |>.moleculeComponentEquiv_componentOfLine
        sourceDeletion.wellFormed.lineEndWellFormed
        (sourceDeletion.deletion.lineEquiv sourceLine)
  rw [hends] at hcomponent
  rw [hcomponent]
  exact congrArg
    (targetDeletion.target.incidence.moleculeComponentOfLine
      targetDeletion.wellFormed.lineEndWellFormed)
    (witness.normalForm.lineEquiv_map sourceLine).symm


set_option maxHeartbeats 1000000 in
/-- Restrict the witness normal-form isomorphism to the source and target
reconstruction components of one exact cluster.  Component coherence supplies
the target cast. -/
noncomputable def Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    MoleculeDataIso
      (definition57ExactClusterReconstructionData source
        sourceDeletion cluster)
      (definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)) :=
  moleculeDataIsoCastTarget
    (congrArg
      (componentRestrictionData targetDeletion.target
        targetDeletion.wellFormed)
      ((Finset.map_singleton
        (PhysicalLabeledMoleculeIso.exactComponentEquiv
          (MoleculeDataIso.toPulledPhysicalIso
            (definition57ExactGlobalDeletionLabeledTarget source
              sourceDeletion)
            targetDeletion.wellFormed
            (moleculeDataIsoCastSource
              (definition57ExactGlobalDeletionLabeledTarget_data source
                sourceDeletion).symm
              witness.normalForm.targetIso))).toEmbedding
        (definition57ExactClusterTargetComponent source
          sourceDeletion cluster)).trans
      (by
        exact congrArg Singleton.singleton
          (witness.component_coherence cluster).symm)))
    ((MoleculeDataIso.toPulledPhysicalIso
      (definition57ExactGlobalDeletionLabeledTarget source
        sourceDeletion)
      targetDeletion.wellFormed
      (moleculeDataIsoCastSource
        (definition57ExactGlobalDeletionLabeledTarget_data source
          sourceDeletion).symm
        witness.normalForm.targetIso)).componentRestrictionDataIso
      {definition57ExactClusterTargetComponent source
        sourceDeletion cluster})

set_option maxHeartbeats 1000000 in
/-- The restricted reconstruction isomorphism transports component line
naming through the witness normal-form target isomorphism. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_targetLine
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.Line) :
    ((componentRestrictionLineNaming targetDeletion.target
        targetDeletion.wellFormed
        {definition57ExactClusterTargetComponent target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)}).symm
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line)).1 =
      witness.normalForm.targetIso.incidenceIso.lineEquiv
        (((componentRestrictionLineNaming sourceDeletion.target
          sourceDeletion.wellFormed
          {definition57ExactClusterTargetComponent source
            sourceDeletion cluster}).symm line).1) := by
  let terminalIso := MoleculeDataIso.toPulledPhysicalIso
    (definition57ExactGlobalDeletionLabeledTarget source
      sourceDeletion)
    targetDeletion.wellFormed
    (moleculeDataIsoCastSource
      (definition57ExactGlobalDeletionLabeledTarget_data source
        sourceDeletion).symm
      witness.normalForm.targetIso)
  have hcomponents :
      ({definition57ExactClusterTargetComponent source
          sourceDeletion cluster} :
        Finset sourceDeletion.target.incidence.MoleculeComponent).map
          terminalIso.exactComponentEquiv.toEmbedding =
        {definition57ExactClusterTargetComponent target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)} :=
    (Finset.map_singleton terminalIso.exactComponentEquiv.toEmbedding
      (definition57ExactClusterTargetComponent source
        sourceDeletion cluster)).trans
      (congrArg Singleton.singleton
        (witness.component_coherence cluster).symm)
  have hread := componentRestrictionDataIsoCastTarget_lineNaming
    terminalIso
    {definition57ExactClusterTargetComponent source
      sourceDeletion cluster}
    {definition57ExactClusterTargetComponent target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)}
    hcomponents line
  simp [terminalIso, moleculeDataIsoCastSource,
    definition57ExactGlobalDeletionLabeledTarget_data,
    MoleculeDataIso.pulledLabeledMolecule,
    MoleculeDataIso.toPulledPhysicalIso] at hread
  convert hread using 1
  · unfold Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso
    rfl
  · rfl

set_option maxHeartbeats 1000000 in
/-- The source line represented by a reconstructed target line is exactly
the relabeling image of the source line represented before transport. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_sourceLine
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.Line) :
    definition57ExactClusterSourceLine target targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
          line) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (definition57ExactClusterSourceLine source sourceDeletion
          cluster line) := by
  unfold definition57ExactClusterSourceLine
  rw [witness.reconstructionDataIso_targetLine cluster line]
  let sourceLine := sourceDeletion.deletion.lineEquiv.symm
    (((componentRestrictionLineNaming sourceDeletion.target
      sourceDeletion.wellFormed
      {definition57ExactClusterTargetComponent source
        sourceDeletion cluster}).symm line).1)
  have hmap := witness.normalForm.lineEquiv_map sourceLine
  have hsource : sourceDeletion.deletion.lineEquiv sourceLine =
      ((componentRestrictionLineNaming sourceDeletion.target
        sourceDeletion.wellFormed
        {definition57ExactClusterTargetComponent source
          sourceDeletion cluster}).symm line).1 :=
    sourceDeletion.deletion.lineEquiv.apply_symm_apply _
  rw [hsource] at hmap
  rw [hmap]
  rw [targetDeletion.deletion.lineEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- Reconstructed line labels commute with the induced ambient
permutation under the endpoint reconstruction isomorphism. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_label_eq
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (line : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.Line) :
    ((definition57ExactClusterReconstructionMolecule target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        targetLabelBounds targetLabelInjective).lineLabelEquiv
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (definition57ExactCanonicalAmbientRealization source
          sourceLabelBounds sourceLabelInjective)
        (definition57ExactCanonicalAmbientRealization target
          targetLabelBounds targetLabelInjective)
        (((definition57ExactClusterReconstructionMolecule source
          sourceDeletion cluster
          sourceLabelBounds sourceLabelInjective).lineLabelEquiv
          line)).1 := by
  apply Subtype.ext
  change target.molecule.labels
      (definition57ExactClusterSourceLine target targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
          line)) =
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (definition57ExactCanonicalAmbientRealization source
        sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalAmbientRealization target
        targetLabelBounds targetLabelInjective)
      ⟨source.molecule.labels
        (definition57ExactClusterSourceLine source sourceDeletion
          cluster line), sourceLabelBounds _⟩).1
  rw [show definition57ExactClusterSourceLine target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv
        line) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (definition57ExactClusterSourceLine source sourceDeletion
          cluster line) from
    witness.reconstructionDataIso_sourceLine cluster line]
  have h := definition57ExactEquation510InducedAmbientPermutation_lineLabel
    relabeling
    (definition57ExactCanonicalAmbientRealization source
      sourceLabelBounds sourceLabelInjective)
    (definition57ExactCanonicalAmbientRealization target
      targetLabelBounds targetLabelInjective)
    (definition57ExactClusterSourceLine source sourceDeletion
      cluster line)
  exact (congrArg Subtype.val h).symm

set_option maxHeartbeats 1000000 in
/-- The target reconstructed particle set is the induced-permutation
image of the source reconstructed particle set. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_particleSet_eq
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    (definition57ExactClusterReconstructionMolecule target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        targetLabelBounds targetLabelInjective).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (definition57ExactCanonicalAmbientRealization source
            sourceLabelBounds sourceLabelInjective)
          (definition57ExactCanonicalAmbientRealization target
            targetLabelBounds targetLabelInjective))
        (definition57ExactClusterReconstructionMolecule source
          sourceDeletion cluster
          sourceLabelBounds sourceLabelInjective).particleSet :=
  definition53OneLayerCMolecule_particleSet_eq_image_of_iso_label
    (definition57ExactClusterReconstructionMolecule source
      sourceDeletion cluster
      sourceLabelBounds sourceLabelInjective)
    (definition57ExactClusterReconstructionMolecule target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      targetLabelBounds targetLabelInjective)
    (witness.reconstructionDataIso cluster)
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (definition57ExactCanonicalAmbientRealization source
        sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalAmbientRealization target
        targetLabelBounds targetLabelInjective))
    (witness.reconstructionDataIso_label_eq sourceLabelBounds
      targetLabelBounds sourceLabelInjective targetLabelInjective cluster)

/-- The endpoint source-deleted-edge target equivalence commutes with the
terminal edge equivalence induced by the source relabeling isomorphism. -/
theorem definition57ExactClusterSourceDeletedEdgeTargetEquiv_natural_at
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (cluster : Definition57ExactCluster source.molecule)
    (edge : Definition57ExactClusterDeletedEdge source cluster) :
    definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
        (definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster edge) =
      AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        sourceDeletion.deletion targetDeletion.deletion
        (definition57ExactClusterSourceDeletedEdgeTargetEquiv source
          sourceDeletion cluster edge) := by
  unfold definition57ExactClusterSourceDeletedEdgeTargetEquiv
    definition57ExactClusterDeletedEdgeEquiv
    AllODeletion.terminalEdgeEquivOfSourceIso
    AllODeletion.terminalCSkeletonEdgeEquivOfSourceIso
    definition57ExactClusterTargetEdgeSegmentEquiv
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- Target-edge naming for the reconstructed cluster commutes with the
witness normal-form target isomorphism. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_targetEdge
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (edge : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.Edge) :
    (definition57ExactClusterTargetEdgeEquiv target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
      ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        edge)).1 =
      witness.normalForm.targetIso.incidenceIso.edgeEquiv
        ((definition57ExactClusterTargetEdgeEquiv source
          sourceDeletion cluster edge).1) := by
  change
    ((componentRestrictionEdgeNaming targetDeletion.target
      {definition57ExactClusterTargetComponent target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)}).symm
      ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        edge)).1 =
      witness.normalForm.targetIso.incidenceIso.edgeEquiv
        (((componentRestrictionEdgeNaming sourceDeletion.target
          {definition57ExactClusterTargetComponent source
            sourceDeletion cluster}).symm edge).1)
  let terminalIso := MoleculeDataIso.toPulledPhysicalIso
    (definition57ExactGlobalDeletionLabeledTarget source
      sourceDeletion)
    targetDeletion.wellFormed
    (moleculeDataIsoCastSource
      (definition57ExactGlobalDeletionLabeledTarget_data source
        sourceDeletion).symm
      witness.normalForm.targetIso)
  have hcomponents :
      ({definition57ExactClusterTargetComponent source
          sourceDeletion cluster} :
        Finset sourceDeletion.target.incidence.MoleculeComponent).map
          terminalIso.exactComponentEquiv.toEmbedding =
        {definition57ExactClusterTargetComponent target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)} :=
    (Finset.map_singleton terminalIso.exactComponentEquiv.toEmbedding
      (definition57ExactClusterTargetComponent source
        sourceDeletion cluster)).trans
      (congrArg Singleton.singleton
        (witness.component_coherence cluster).symm)
  have hread := componentRestrictionDataIsoCastTarget_edgeNaming
    terminalIso
    {definition57ExactClusterTargetComponent source
      sourceDeletion cluster}
    {definition57ExactClusterTargetComponent target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling cluster)}
    hcomponents edge
  simp [terminalIso, moleculeDataIsoCastSource,
    definition57ExactGlobalDeletionLabeledTarget_data,
    MoleculeDataIso.pulledLabeledMolecule,
    MoleculeDataIso.toPulledPhysicalIso] at hread
  convert hread using 1
  unfold Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso
  all_goals rfl


set_option maxHeartbeats 1000000 in
/-- The reconstruction isomorphism sends every source reconstructed
deleted edge to the transported target reconstructed deleted edge. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionDeletedEdge_map
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (edge : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.CSkeletonEdge) :
    definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((witness.reconstructionDataIso cluster).incidenceIso
            |>.cSkeletonEdgeEquiv edge) =
      definition57ExactClusterDeletedEdgeEquiv
        relabeling.dataIso.incidenceIso cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv source
          sourceDeletion cluster edge) := by
  let sourceReconstruction :=
    definition57ExactClusterReconstructionData source
      sourceDeletion cluster
  let targetCluster :=
    definition57ExactEquation510UniformClusterEquiv relabeling cluster
  let targetReconstruction :=
    definition57ExactClusterReconstructionData target
      targetDeletion targetCluster
  let reconstructionIso := witness.reconstructionDataIso cluster
  let sourceEdge :=
    (definition57ExactClusterReconstructionData_isCMolecule source
      sourceDeletion cluster).cSkeletonEdgeRepresentative edge
  have hsourceSegment :
      sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge = edge := by
    exact (definition57ExactClusterReconstructionData_isCMolecule source
      sourceDeletion cluster).cSkeletonEdgeEquivEdge.symm_apply_apply
        edge
  have htargetSegment :
      targetReconstruction.incidence.maximalOvSegmentOf
          (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
        reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge := by
    calc
      targetReconstruction.incidence.maximalOvSegmentOf
            (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
          reconstructionIso.incidenceIso.cSkeletonEdgeEquiv
            (sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge) :=
        (reconstructionIso.incidenceIso
          |>.cSkeletonEdgeEquiv_maximalOvSegmentOf sourceEdge).symm
      _ = reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge := by
        rw [hsourceSegment]
  have hsourceFactor :=
    definition57ExactCluster_targetEdgeEquiv_source source
      sourceDeletion cluster sourceEdge
  rw [show sourceReconstruction.incidence.maximalOvSegmentOf sourceEdge =
      edge from hsourceSegment] at hsourceFactor
  have htargetFactor :=
    definition57ExactCluster_targetEdgeEquiv_source target
      targetDeletion targetCluster
      (reconstructionIso.incidenceIso.edgeEquiv sourceEdge)
  rw [show targetReconstruction.incidence.maximalOvSegmentOf
      (reconstructionIso.incidenceIso.edgeEquiv sourceEdge) =
        reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge from
      htargetSegment] at htargetFactor
  apply (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
    targetDeletion targetCluster).injective
  apply Subtype.ext
  calc
    (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        targetDeletion targetCluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion targetCluster
          (reconstructionIso.incidenceIso.cSkeletonEdgeEquiv edge))).1 =
      (definition57ExactClusterTargetEdgeEquiv target
        targetDeletion targetCluster
        (reconstructionIso.incidenceIso.edgeEquiv sourceEdge)).1 :=
      congrArg Subtype.val htargetFactor.symm
    _ = witness.normalForm.targetIso.incidenceIso.edgeEquiv
        ((definition57ExactClusterTargetEdgeEquiv source
          sourceDeletion cluster sourceEdge).1) :=
      Definition57ExactCanonicalDockingWitnessAt.reconstructionDataIso_targetEdge witness cluster sourceEdge
    _ = AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        sourceDeletion.deletion targetDeletion.deletion
        ((definition57ExactClusterTargetEdgeEquiv source
          sourceDeletion cluster sourceEdge).1) :=
      AllODeletionIsoNormalFormWitness.targetIso_edgeEquiv_eq_terminalEdgeEquivOfSourceIso relabeling.dataIso
        sourceDeletion.deletion targetDeletion.deletion
        witness.normalForm _
    _ = AllODeletion.terminalEdgeEquivOfSourceIso relabeling.dataIso
        sourceDeletion.deletion targetDeletion.deletion
        ((definition57ExactClusterSourceDeletedEdgeTargetEquiv source
          sourceDeletion cluster
          (definition57ExactClusterReconstructionDeletedEdgeEquiv source
            sourceDeletion cluster edge)).1) := by
      rw [hsourceFactor]
    _ = (definition57ExactClusterSourceDeletedEdgeTargetEquiv target
        targetDeletion targetCluster
        (definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster
          (definition57ExactClusterReconstructionDeletedEdgeEquiv source
            sourceDeletion cluster edge))).1 :=
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv_natural_at cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv source
          sourceDeletion cluster edge)).symm

/-- If source and target raw edges carry the corresponding deleted-edge
certificates, the target raw edge is exactly the image of the source raw edge
under the endpoint reconstruction isomorphism. -/
theorem Definition57ExactCanonicalDockingWitnessAt.reconstructionRawEdge_eq
    {ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (sourceDeletedEdge : Definition57ExactClusterDeletedEdge source cluster)
    (sourceEdge : (definition57ExactClusterReconstructionData source
      sourceDeletion cluster).incidence.Edge)
    (targetEdge : (definition57ExactClusterReconstructionData target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).incidence.Edge)
    (hsource :
      definition57ExactClusterReconstructionDeletedEdgeEquiv source
          sourceDeletion cluster
          ((definition57ExactClusterReconstructionData source
            sourceDeletion cluster).incidence.maximalOvSegmentOf
              sourceEdge) = sourceDeletedEdge)
    (htarget :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((definition57ExactClusterReconstructionData target
            targetDeletion
            (definition57ExactEquation510UniformClusterEquiv relabeling
              cluster)).incidence.maximalOvSegmentOf targetEdge) =
        definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster sourceDeletedEdge) :
    targetEdge =
      (witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        sourceEdge := by
  have hdeleted :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((definition57ExactClusterReconstructionData target
            targetDeletion
            (definition57ExactEquation510UniformClusterEquiv relabeling
              cluster)).incidence.maximalOvSegmentOf targetEdge) =
        definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((witness.reconstructionDataIso cluster).incidenceIso.cSkeletonEdgeEquiv
            ((definition57ExactClusterReconstructionData source
              sourceDeletion cluster).incidence.maximalOvSegmentOf
                sourceEdge)) := by
    rw [htarget, witness.reconstructionDeletedEdge_map cluster]
    rw [hsource]
  have hsegment :
      (definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge =
        (witness.reconstructionDataIso cluster).incidenceIso.cSkeletonEdgeEquiv
          ((definition57ExactClusterReconstructionData source
            sourceDeletion cluster).incidence.maximalOvSegmentOf
              sourceEdge) :=
    (definition57ExactClusterReconstructionDeletedEdgeEquiv target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).injective hdeleted
  have hmax :
      (definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge =
      (definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf
        ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
          sourceEdge) := by
    rw [hsegment]
    exact RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf
      (witness.reconstructionDataIso cluster).incidenceIso sourceEdge
  have hsame :
      (definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.SameMaximalOvSegment targetEdge
        ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
          sourceEdge) :=
    (definition57ExactClusterReconstructionData target
      targetDeletion
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      ((definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge)
      ((definition57ExactClusterReconstructionData target
        targetDeletion
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.mem_maximalOvSegmentOf targetEdge)
      (by
        rw [hmax]
        exact (definition57ExactClusterReconstructionData target
          targetDeletion
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)).incidence.mem_maximalOvSegmentOf _)
  exact (definition57ExactClusterReconstructionData_isCMolecule target
    targetDeletion
    (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
    |>.sameMaximalOvSegment_iff_eq _ _).mp hsame



set_option maxHeartbeats 1000000 in
/-- Package the endpoint reconstruction isomorphism, particle-set law,
and label law as canonical endpoint-local cluster docking data. -/
noncomputable def Definition57ExactCanonicalDockingWitnessAt.clusterMoleculeDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (cluster : Definition57ExactCluster source.molecule) :
    Definition57ExactEquation510ClusterMoleculeDockingAt
      (definition57ExactCanonicalCarrierBoundary_of_labels source
        sourceDeletion sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective)
      relabeling cluster where
  iso := witness.reconstructionDataIso cluster
  particleSet_eq := witness.reconstructionDataIso_particleSet_eq
    sourceLabelBounds targetLabelBounds sourceLabelInjective
      targetLabelInjective cluster
  label_eq := witness.reconstructionDataIso_label_eq
    sourceLabelBounds targetLabelBounds sourceLabelInjective
      targetLabelInjective cluster

end

end Boltzmann.HardSphere
