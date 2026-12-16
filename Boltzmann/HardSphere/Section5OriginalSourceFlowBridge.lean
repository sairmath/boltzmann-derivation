module

public import Boltzmann.HardSphere.Section5CanonicalDeletionPaperTransport
public import Boltzmann.HardSphere.Section5ActualAEProductPresentation

/-!
# The actual source cluster product reads the original base product

Reuse the existing physical-subset product reindexing and canonical
all-O docking. First compare the two deletions of the literal target;
then the trace reconstruction is the already proved canonical base component.
These are equalities at every input and time, including exceptional inputs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The physical cluster product is independent of its complete O deletion. -/
theorem canonicalDeletion_clusterProduct_eq
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (firstDeletion secondDeletion : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (injective : Function.Injective M.molecule.labels)
    (fullLabels : M.molecule.labels.labelSet = Finset.Icc 1 N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets M
          (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)) time initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets M
          (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)) time initial := by
  apply product_reindex hd positive Lambda Gamma _ _ (Equiv.refl _) _ time initial
  intro index
  let cluster := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm index
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion (identityRelabeling M)
  let docking := witness.clusterMoleculeDockingAt bounds bounds injective injective cluster
  have same := docking.particleSet_eq
  erw [canonicalAmbient_identity M bounds injective fullLabels] at same
  have sameCluster : (identityRelabeling M).dataIso.incidenceIso.deletedClusterEquiv cluster = cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    rfl
  change _ = Finset.image (Equiv.refl (Definition46ParticleLabel N)) _ at same
  have image (labels : Finset (Definition46ParticleLabel N)) :
      labels.image (Equiv.refl _) = labels := Finset.image_id
  rw [image] at same
  change ((definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective).clusters.molecule
    ((identityRelabeling M).dataIso.incidenceIso.deletedClusterEquiv cluster)).particleSet = _ at same
  rw [sameCluster] at same
  exact same.symm

/-- The trace's actual cluster product is exactly the original base-component product. -/
theorem creationTrace_clusterProduct_eq_components
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets M (definition510CreationTrace_carrierBoundary M trace)) time initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition55CanonicalIndexedComponentFamily base).particleSubsets time initial := by
  let clusters := definition510CreationTrace_clusterComponentEquiv M trace
  let indices := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm.trans
    (clusters.trans ((definition55AmbientComponentEnumeration base).symm.trans
      (definition46ParticleLabelEquivFin (definition55AmbientComponentCount base))))
  apply product_reindex hd positive Lambda Gamma _ _ indices _ time initial
  intro index
  let cluster := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm index
  change (definition57ExactClusterReconstructionMolecule M trace.allODeletedCMolecule cluster
    (definition510CreationTrace_labelBounds M trace) (definition510CreationTrace_labelInjective M trace)).particleSet = _
  rw [definition510CreationTrace_reconstructionMolecule_eq M trace cluster]
  change (definition55CanonicalComponentMolecule base (clusters cluster)).particleSet =
    (definition55CanonicalComponentMolecule base (definition55AmbientComponentEnumeration base
      ((definition46ParticleLabelEquivFin _).symm
        ((definition46ParticleLabelEquivFin _) ((definition55AmbientComponentEnumeration base).symm
          (clusters cluster)))))).particleSet
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The actual canonical source product equals the original base product
pointwise, by the same original trace and the existing canonical docking. -/
theorem physicalSource_clusterProduct_eq_originalComponents
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    let target := definition510Equation525PhysicalForget source
    ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
          (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary) time initial =
      ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition55CanonicalIndexedComponentFamily
          (definition510Equation525PhysicalUnderlyingBase source.1)).particleSubsets time initial := by
  dsimp only
  let target := definition510Equation525PhysicalForget source
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  obtain ⟨schedule, ⟨trace⟩⟩ := source.2.2.2
  rw [definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target
    (definition510CreationTrace_labelBounds M trace)]
  exact (canonicalDeletion_clusterProduct_eq M boundary.clusters.globalDeletion trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace) (definition510CreationTrace_labelInjective M trace)
    trace.target_labelSet_eq_full hd positive parameters.Lambda parameters.Gamma time initial).trans
      (creationTrace_clusterProduct_eq_components _ M trace hd positive parameters.Lambda parameters.Gamma time initial)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
