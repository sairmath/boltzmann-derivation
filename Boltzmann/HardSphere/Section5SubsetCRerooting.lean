module

public import Boltzmann.HardSphere.Section5ActualComplementRealization
public import Boltzmann.HardSphere.Section5ActualSubsetCClass

/-!
# Fixed root marking on the actual proper-subset C carrier

Physical labels are the original one-based subset labels. The existing
reroot operation changes only finish markers. The BODY witness therefore
transports with the same trajectory and incidence certificates, and the
existing all-root uniqueness theorem applies after a temporary rerooting.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Read a proper-subset C-molecule as its literal physical one-layer molecule. -/
def physicalOneLayerOfSubsetC {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    Definition57OneLayerMolecule ell where
  molecule := {
    data := M.data
    wellFormed := M.wellFormed
    labels := { toEmbedding := {
      toFun := fun line => (M.particleLabel line).1
      inj' := fun _ _ same => M.lineLabelEquiv.injective (Subtype.ext (Subtype.ext same)) } } }
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq

/-- Physical labels are exactly the original subset, with no normalization. -/
theorem physicalOneLayerOfSubsetC_labelSet {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    (physicalOneLayerOfSubsetC M).molecule.labels.labelSet = M.particleSet.image Subtype.val := by
  ext label
  rw [LineLabeling.mem_labelSet, Finset.mem_image]
  constructor
  · rintro ⟨line, same⟩
    exact ⟨M.particleLabel line, M.particleLabel_mem line, same⟩
  · rintro ⟨particle, member, rfl⟩
    refine ⟨M.lineLabelEquiv.symm ⟨particle, member⟩, ?_⟩
    change (M.lineLabelEquiv (M.lineLabelEquiv.symm ⟨particle, member⟩)).1.1 = particle.1
    rw [Equiv.apply_symm_apply]

/-- The old rerooting on a literal proper-subset C-molecule. -/
def rerootSubsetC {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (roots : Finset ℕ) : Definition53OneLayerCMolecule N ell where
  data := definition57RerootMoleculeData (physicalOneLayerOfSubsetC M).molecule roots
  wellFormed := definition57RerootMoleculeData_wellFormed (physicalOneLayerOfSubsetC M).molecule roots
  isCMolecule := M.isCMolecule
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq
  particleSet := M.particleSet
  lineLabelEquiv := M.lineLabelEquiv

private def rerootSubsetWitness {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition53OneLayerCMolecule N ell) (roots : Finset ℕ)
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau (rerootSubsetC M roots) gamma where
  reduction :=
    { dimension_at_least_two := witness.reduction.dimension_at_least_two
      lowestLayerPositive := witness.reduction.lowestLayerPositive
      epsilon_pos := witness.reduction.epsilon_pos
      tau_pos := witness.reduction.tau_pos
      moleculeWellFormed := (rerootSubsetC M roots).wellFormed
      trajectoryAdmissible := witness.reduction.trajectoryAdmissible
      segmentPieceEquiv := witness.reduction.segmentPieceEquiv
      events :=
        { eventTime := witness.reduction.events.eventTime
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

private def originalSubsetWitness {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition53OneLayerCMolecule N ell) (roots : Finset ℕ)
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau (rerootSubsetC M roots) gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma where
  reduction :=
    { dimension_at_least_two := witness.reduction.dimension_at_least_two
      lowestLayerPositive := witness.reduction.lowestLayerPositive
      epsilon_pos := witness.reduction.epsilon_pos
      tau_pos := witness.reduction.tau_pos
      moleculeWellFormed := M.wellFormed
      trajectoryAdmissible := witness.reduction.trajectoryAdmissible
      segmentPieceEquiv := witness.reduction.segmentPieceEquiv
      events :=
        { eventTime := witness.reduction.events.eventTime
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

/-- The actual proper-subset BODY is pointwise independent of the fixed
root marking, including on exceptional inputs; all actual paths are unchanged. -/
theorem actualTopologicalMoleculeEvent_rerootSubsetC_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (M : Definition53OneLayerCMolecule N ell)
    (roots : Finset ℕ) (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (rerootSubsetC M roots) initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial :=
  ⟨fun ⟨witness⟩ => ⟨originalSubsetWitness M roots witness⟩,
    fun ⟨witness⟩ => ⟨rerootSubsetWitness M roots witness⟩⟩

/-- Actual free-ended C BODY witnesses on the same proper subset and the
same fixed root marking determine a complete physical isomorphism. -/
theorem actualTopologicalMoleculeEvent_subset_fixedRoots_unique
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (first second : Definition53OneLayerCMolecule N ell)
    (sameSet : first.particleSet = second.particleSet)
    (firstFull : first.data.IsFull) (secondFull : second.data.IsFull)
    (firstNoLinks : first.data.incidence.linkCount = 0)
    (secondNoLinks : second.data.incidence.linkCount = 0)
    (sameRoots : (physicalOneLayerOfSubsetC first).molecule.labels.rootLabelSet first.data.layers =
      (physicalOneLayerOfSubsetC second).molecule.labels.rootLabelSet second.data.layers)
    {initial : Definition51FullConfiguration d N}
    (firstEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first initial)
    (secondEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second initial) :
    Nonempty (PhysicalLabeledMoleculeIso (physicalOneLayerOfSubsetC first).molecule
      (physicalOneLayerOfSubsetC second).molecule) := by
  let firstAll := rerootSubsetC first (Finset.Icc 1 N)
  let secondAll := rerootSubsetC second (Finset.Icc 1 N)
  have firstRoots (line : firstAll.data.incidence.Line) : firstAll.data.layers.IsRootLine line :=
    (definition57RerootLayerData_isRootLine_iff _ _ _).mpr (first.particleLabel line).2
  have secondRoots (line : secondAll.data.incidence.Line) : secondAll.data.layers.IsRootLine line :=
    (definition57RerootLayerData_isRootLine_iff _ _ _).mpr (second.particleLabel line).2
  obtain ⟨iso, labels⟩ := actualTopologicalMoleculeEvent_normalized_unique hd positive Lambda Gamma tau
    (first := firstAll) (second := secondAll) sameSet firstFull secondFull firstNoLinks secondNoLinks
    firstRoots secondRoots
    ((actualTopologicalMoleculeEvent_rerootSubsetC_iff hd positive Lambda Gamma tau first _ initial).mpr firstEvent)
    ((actualTopologicalMoleculeEvent_rerootSubsetC_iff hd positive Lambda Gamma tau second _ initial).mpr secondEvent)
  let allIso : PhysicalLabeledMoleculeIso (physicalOneLayerOfSubsetC firstAll).molecule
      (physicalOneLayerOfSubsetC secondAll).molecule :=
    ⟨iso, fun line => congrArg Subtype.val (labels line)⟩
  let roots := (physicalOneLayerOfSubsetC first).molecule.labels.rootLabelSet first.data.layers
  let firstRecovery := definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    (physicalOneLayerOfSubsetC first).molecule ⟨first.lowestLayer_eq, first.highestLayer_eq⟩ roots rfl
  let secondRecovery := definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    (physicalOneLayerOfSubsetC second).molecule ⟨second.lowestLayer_eq, second.highestLayer_eq⟩ roots sameRoots
  exact ⟨firstRecovery.trans ((physicalIso_reroot allIso roots).trans secondRecovery.symm)⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
