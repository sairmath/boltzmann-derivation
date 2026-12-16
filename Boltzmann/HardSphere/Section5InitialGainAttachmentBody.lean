module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestDynamics
public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory

/-!
# The actual first-layer BODY event after initial-link attachment

The C/O deletion maps retain their literal line, edge and cluster readers.
The canonical C-cluster restriction therefore differs only in its internal
initial links.  Its actual particle set, finite line chart, trajectory,
reduction segments and event clocks are retained.  These are the BODY
and ordered-contact readers used by the corrected first PAPER step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentBody
open Classical Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Section5FirstPieceInitialForestAttachment Section5FirstPieceInitialForestDynamics
open scoped NNReal
noncomputable section

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)
  (noLinks : M.molecule.data.incidence.linkCount = 0)
  (deleted : AllODeletedCMolecule M.molecule.data)

/-- The same C/O cluster selects the original complete target component. -/
theorem attachedTargetComponent (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterTargetComponent (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster =
      definition57ExactClusterTargetComponent M deleted cluster := by
  unfold definition57ExactClusterTargetComponent definition57AllODeletionCluster
  rw [attachedDeleted_clusterEquiv]
  rfl

/-- Expose the unchanged physical fields before elaborating dynamic
certificates. The links are exactly those of the actual restriction. -/
private def alignedData (cluster : Definition57ExactCluster M.molecule) : MoleculeData where
  incidence := {
    (definition57ExactClusterReconstructionData M deleted cluster).incidence with
    linkCount := (componentRestrictionData
      (attachedDeleted M forest included noLinks deleted).target
      (attachedDeleted M forest included noLinks deleted).wellFormed
      {definition57ExactClusterTargetComponent M deleted cluster}).incidence.linkCount }
  layers := {
    bounds := (definition57ExactClusterReconstructionData M deleted cluster).layers.bounds
    atomLayer := (definition57ExactClusterReconstructionData M deleted cluster).layers.atomLayer
    startLayer := (definition57ExactClusterReconstructionData M deleted cluster).layers.startLayer
    finishLayer := (definition57ExactClusterReconstructionData M deleted cluster).layers.finishLayer }
  links := {
    linkEnds := (componentRestrictionData
      (attachedDeleted M forest included noLinks deleted).target
      (attachedDeleted M forest included noLinks deleted).wellFormed
      {definition57ExactClusterTargetComponent M deleted cluster}).links.linkEnds }

private theorem alignedData_wellFormed (cluster : Definition57ExactCluster M.molecule) :
    (alignedData M forest included noLinks deleted cluster).WellFormed := by
  change (componentRestrictionData (attachedDeleted M forest included noLinks deleted).target
    (attachedDeleted M forest included noLinks deleted).wellFormed
    {definition57ExactClusterTargetComponent M deleted cluster}).WellFormed
  exact canonicalRestrictionWellFormed
    (attachedDeleted M forest included noLinks deleted).wellFormed
    {definition57ExactClusterTargetComponent M deleted cluster}

variable {N : ℕ}
  (bounds : ∀ line : M.molecule.data.incidence.Line,
    M.molecule.labels line ∈ Finset.Icc 1 N)

/-- The attached canonical cluster, expressed on the original selected
component. This construction retains the physical finite chart literally;
only the internal initial-link carrier is changed. -/
def alignedCluster (cluster : Definition57ExactCluster M.molecule) :
    Definition53OneLayerCMolecule N 1 where
  data := alignedData M forest included noLinks deleted cluster
  wellFormed := alignedData_wellFormed M forest included noLinks deleted cluster
  isCMolecule := (definition57ExactClusterReconstructionMolecule M deleted cluster
    bounds M.molecule.labels.injective).isCMolecule
  layer_positive := M.layer_positive
  lowestLayer_eq := (definition57ExactClusterReconstructionMolecule M deleted cluster
    bounds M.molecule.labels.injective).lowestLayer_eq
  highestLayer_eq := (definition57ExactClusterReconstructionMolecule M deleted cluster
    bounds M.molecule.labels.injective).highestLayer_eq
  particleSet := (definition57ExactClusterReconstructionMolecule M deleted cluster
    bounds M.molecule.labels.injective).particleSet
  lineLabelEquiv := (definition57ExactClusterReconstructionMolecule M deleted cluster
    bounds M.molecule.labels.injective).lineLabelEquiv

private def attachedClusterAt (cluster : Definition57ExactCluster M.molecule)
    (component : (attachedDeleted M forest included noLinks deleted).target.incidence.MoleculeComponent)
    (lineMap : M.molecule.data.incidence.Line ≃
      (attachedDeleted M forest included noLinks deleted).target.incidence.Line) :
    Definition53OneLayerCMolecule N 1 := by
  let target := (attachedDeleted M forest included noLinks deleted).target
  let targetWF := (attachedDeleted M forest included noLinks deleted).wellFormed
  let naming := componentRestrictionLineNaming target targetWF {component}
  let name := fun line : (componentRestrictionData target targetWF {component}).incidence.Line =>
    (⟨M.molecule.labels (lineMap.symm (naming.symm line).1), bounds _⟩ : Definition46ParticleLabel N)
  refine {
    data := componentRestrictionData target targetWF {component}
    wellFormed := canonicalRestrictionWellFormed targetWF {component}
    isCMolecule := ?_
    layer_positive := M.layer_positive
    lowestLayer_eq := (definition57ExactClusterReconstructionMolecule M deleted cluster
      bounds M.molecule.labels.injective).lowestLayer_eq
    highestLayer_eq := (definition57ExactClusterReconstructionMolecule M deleted cluster
      bounds M.molecule.labels.injective).highestLayer_eq
    particleSet := Finset.image name Finset.univ
    lineLabelEquiv := Equiv.ofBijective
      (fun line => ⟨name line, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) ?_ }
  · intro atom
    exact (attachedDeleted M forest included noLinks deleted).isCMolecule
      ((componentRestrictionAtomNaming target {component}).symm atom).1
  · constructor
    · intro first second equal
      apply naming.symm.injective
      apply Subtype.ext
      apply lineMap.symm.injective
      apply M.molecule.labels.injective
      exact congrArg (fun label => label.1.1) equal
    · rintro ⟨label, member⟩
      obtain ⟨line, _member, equal⟩ := Finset.mem_image.mp member
      exact ⟨line, Subtype.ext equal⟩

/-- Alignment is an equality with the ACTUAL canonical reconstructed
cluster, not a replacement by an assumed physically isomorphic molecule. -/
theorem attachedCluster_eq_aligned (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterReconstructionMolecule (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster bounds
        (attached M forest included noLinks).molecule.labels.injective =
      alignedCluster M forest included noLinks deleted bounds cluster := by
  change attachedClusterAt M forest included noLinks deleted bounds cluster
      (definition57ExactClusterTargetComponent (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster)
      (attachedDeleted M forest included noLinks deleted).deletion.lineEquiv = _
  rw [attachedTargetComponent, attachedDeleted_lineEquiv]
  rfl

/-- Initial links do not change the particle subset selected by a cluster. -/
theorem attachedCluster_particleSet (cluster : Definition57ExactCluster M.molecule) :
    (definition57ExactClusterReconstructionMolecule (attached M forest included noLinks)
      (attachedDeleted M forest included noLinks deleted) cluster bounds
      (attached M forest included noLinks).molecule.labels.injective).particleSet =
    (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
      M.molecule.labels.injective).particleSet := by
  rw [attachedCluster_eq_aligned]
  rfl

/-- Attach initial links to a BODY witness. Every dynamic field is retained
literally, including the collision enumeration and the segment clocks. -/
def toAlignedWitness (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d
      (definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
        M.molecule.labels.injective) gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau
      (alignedCluster M forest included noLinks deleted bounds cluster) gamma where
  reduction := {
    dimension_at_least_two := witness.reduction.dimension_at_least_two
    lowestLayerPositive := witness.reduction.lowestLayerPositive
    epsilon_pos := witness.reduction.epsilon_pos
    tau_pos := witness.reduction.tau_pos
    moleculeWellFormed := (alignedCluster M forest included noLinks deleted bounds cluster).wellFormed
    trajectoryAdmissible := witness.reduction.trajectoryAdmissible
    segmentPieceEquiv := witness.reduction.segmentPieceEquiv
    events := {
      eventTime := witness.reduction.events.eventTime
      collisionEquiv := witness.reduction.events.collisionEquiv
      overlapEmbedding := witness.reduction.events.overlapEmbedding
      collision_time := witness.reduction.events.collision_time
      overlap_time := witness.reduction.events.overlap_time }
    collision_incidence := witness.reduction.collision_incidence
    overlap_incidence := witness.reduction.overlap_incidence
    parent_time_order := witness.reduction.parent_time_order
    sameLine_sameParticle := witness.reduction.sameLine_sameParticle
    layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

/-- Forget only the attached initial links in a BODY witness. -/
def fromAlignedWitness (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d
      (definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (alignedCluster M forest included noLinks deleted bounds cluster) gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
        M.molecule.labels.injective) gamma where
  reduction := {
    dimension_at_least_two := witness.reduction.dimension_at_least_two
    lowestLayerPositive := witness.reduction.lowestLayerPositive
    epsilon_pos := witness.reduction.epsilon_pos
    tau_pos := witness.reduction.tau_pos
    moleculeWellFormed := definition57ExactClusterReconstructionData_wellFormed M deleted cluster
    trajectoryAdmissible := witness.reduction.trajectoryAdmissible
    segmentPieceEquiv := witness.reduction.segmentPieceEquiv
    events := {
      eventTime := witness.reduction.events.eventTime
      collisionEquiv := witness.reduction.events.collisionEquiv
      overlapEmbedding := witness.reduction.events.overlapEmbedding
      collision_time := witness.reduction.events.collision_time
      overlap_time := witness.reduction.events.overlap_time }
    collision_incidence := witness.reduction.collision_incidence
    overlap_incidence := witness.reduction.overlap_incidence
    parent_time_order := witness.reduction.parent_time_order
    sameLine_sameParticle := witness.reduction.sameLine_sameParticle
    layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

/-- The ordered-contact window uses the same segment-piece equivalence. -/
theorem toAlignedWitness_segmentPieceEquiv
    (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d
      (definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
        M.molecule.labels.injective) gamma) :
    (toAlignedWitness M forest included noLinks deleted bounds cluster witness).reduction.segmentPieceEquiv =
      witness.reduction.segmentPieceEquiv := rfl

/-- Forgetting the added links also retains the same segment clocks. -/
theorem fromAlignedWitness_segmentPieceEquiv
    (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d
      (definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (alignedCluster M forest included noLinks deleted bounds cluster) gamma) :
    (fromAlignedWitness M forest included noLinks deleted bounds cluster witness).reduction.segmentPieceEquiv =
      witness.reduction.segmentPieceEquiv := rfl

/-- The physical label of each aligned cluster edge is unchanged. -/
theorem alignedCluster_edgeLabel (cluster : Definition57ExactCluster M.molecule)
    (edge : (definition57ExactClusterReconstructionData M deleted cluster).incidence.Edge) :
    (alignedCluster M forest included noLinks deleted bounds cluster).particleLabel
        ((alignedCluster M forest included noLinks deleted bounds cluster).data.incidence.lineOfEdge edge) =
      (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
        M.molecule.labels.injective).particleLabel
        ((definition57ExactClusterReconstructionData M deleted cluster).incidence.lineOfEdge edge) := rfl

/-- In the unchanged physical chart, even the exceptional trajectory
fallback is the same actual function. -/
theorem alignedCluster_moleculePartialTrajectory
    (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Definition51FullConfiguration d N) :
    moleculePartialTrajectory hd positive Lambda Gamma
        (alignedCluster M forest included noLinks deleted bounds cluster) initial =
      moleculePartialTrajectory hd positive Lambda Gamma
        (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
          M.molecule.labels.injective) initial := rfl

/-- Each actual canonical C-cluster has the same BODY event pointwise. -/
theorem actualTopologicalMoleculeEvent_attached_iff
    (cluster : Definition57ExactCluster M.molecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition57ExactClusterReconstructionMolecule (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) cluster bounds
          (attached M forest included noLinks).molecule.labels.injective) initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
          M.molecule.labels.injective) initial := by
  rw [attachedCluster_eq_aligned]
  exact ⟨fun ⟨witness⟩ => ⟨fromAlignedWitness M forest included noLinks deleted bounds cluster witness⟩,
    fun ⟨witness⟩ => ⟨toAlignedWitness M forest included noLinks deleted bounds cluster witness⟩⟩

/-- The whole first-layer BODY product is unchanged on every ambient
configuration; no AE hypothesis or output integrability premise is used. -/
theorem clusterSupportIndicator_attached
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds
          M.molecule.labels.injective) hd positive Lambda Gamma tau initial =
      clusterSupportIndicator (attached M forest included noLinks)
        (definition57ExactCanonicalCarrierBoundary_of_labels (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) bounds
          (attached M forest included noLinks).molecule.labels.injective)
        hd positive Lambda Gamma tau initial := by
  apply Finset.prod_congr rfl
  intro cluster _member
  change (if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
      (definition57ExactClusterReconstructionMolecule M deleted cluster bounds
        M.molecule.labels.injective) initial then (1 : ℝ) else 0) =
    if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
      (definition57ExactClusterReconstructionMolecule (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster bounds
        (attached M forest included noLinks).molecule.labels.injective) initial then 1 else 0
  rw [actualTopologicalMoleculeEvent_attached_iff]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentBody
