module

public import Boltzmann.HardSphere.Section5MarkedActualOperatorComposition
public import Boltzmann.HardSphere.Section5CanonicalDeletedBounds
public import Boltzmann.HardSphere.Section5ActualAEProductPresentation

/-!
# The original mixed update and its actual marked components

The complete original cluster partition and existing physical subset paths
identify each marked block of the whole update. Existing geometric-history
comparisons are used only on actual BODY support. This supplies the flow
comparison needed to connect the proved local operator composition to E_H.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev whole := markedActualRootedOneLayer split small
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part
private abbrev wholeB := definition57ExactCanonicalCarrierBoundary_of_labels
  (whole split small) (markedActualRootedDeletion split small roots)
  (markedActualRootedBounds split small roots) (whole split small).molecule.labels.injective
private abbrev localB (part : Part split small Hprev) := definition57ExactCanonicalCarrierBoundary_of_labels
  (localM split small Hprev part) (markedActualDeletion split small Hprev roots part)
  (markedActualComponentBounds split small Hprev roots part) (localM split small Hprev part).molecule.labels.injective
private abbrev originalCluster (part : Part split small Hprev)
    (cluster : Definition57ExactCluster (localM split small Hprev part).molecule) :=
  definition514ActualComponentClusterFamilyEquiv (retained split small) Hprev ⟨part, cluster⟩

private theorem cluster_sets (part : Part split small Hprev)
    (cluster : Definition57ExactCluster (localM split small Hprev part).molecule) :
    ((localB split small Hprev roots part).clusters.molecule cluster).particleSet =
      ((wholeB split small roots).clusters.molecule (originalCluster split small Hprev part cluster)).particleSet := by
  cases part with
  | none =>
    exact (section5ParticleSet_eq_of_labelMap
      (restrictedActualClusterDataIso (whole split small)
        (definition514ActualComponentSet (retained split small) Hprev none)
        (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots none) cluster)
      (restrictedActualClusterDataIso_particleLabel (whole split small)
        (definition514ActualComponentSet (retained split small) Hprev none)
        (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots none) cluster
        (markedActualRootedBounds split small roots))).symm
  | some root =>
    exact (section5ParticleSet_eq_of_labelMap
      (restrictedActualClusterDataIso (whole split small)
        (definition514ActualComponentSet (retained split small) Hprev (some root))
        (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots (some root)) cluster)
      (restrictedActualClusterDataIso_particleLabel (whole split small)
        (definition514ActualComponentSet (retained split small) Hprev (some root))
        (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots (some root)) cluster
        (markedActualRootedBounds split small roots))).symm

private theorem local_caps (part : Part split small Hprev) :
    ((markedActualDeletion split small Hprev roots part).target.incidence.lineCollisionGraph
      (markedActualDeletion split small Hprev roots part).wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
        parameters.Lambda parameters.Gamma := by
  apply canonicalDeleted_componentCaps_of_exactBounds (localM split small Hprev part)
    (markedActualDeletion split small Hprev roots part) parameters
  have regular := definition57ExactFAtRoot_canonicalComponentRestriction (retained split small)
    (definition514ActualComponentSet (retained split small) Hprev part)
  cases part with
  | none => exact regular.1.2.2.2.2.1
  | some root => exact regular.1.2.2.2.2.1

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem partial_on (part : Part split small Hprev) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N)
    (member : label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet) :
    ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets (whole split small) (wholeB split small roots)) tau.1 initial label =
      ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets (localM split small Hprev part) (localB split small Hprev roots part))
        tau.1 initial label := by
  obtain ⟨line, lineEq⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet label.1).mp member
  let cluster := definition57ExactClusterOfLine (localM split small Hprev part).molecule line
  let inside : Definition57ExactClusterLine (localM split small Hprev part) cluster := ⟨line, rfl⟩
  let localLine := ((localB split small Hprev roots part).clusters.realizes cluster).lineEquiv.symm inside
  have physical : ((localB split small Hprev roots part).clusters.molecule cluster).particleLabel localLine = label := by
    apply Subtype.ext
    have same := ((localB split small Hprev roots part).clusters.realizes cluster).label_eq localLine
    dsimp only [localLine] at same
    rw [Equiv.apply_symm_apply] at same
    exact same.trans lineEq
  have localMem : label ∈ ((localB split small Hprev roots part).clusters.molecule cluster).particleSet :=
    physical ▸ ((localB split small Hprev roots part).clusters.molecule cluster).particleLabel_mem localLine
  let original := originalCluster split small Hprev part cluster
  have same := cluster_sets split small Hprev roots part cluster
  have globalMem : label ∈ ((wholeB split small roots).clusters.molecule original).particleSet := same ▸ localMem
  have localSubset : (definition57PhysicalClusterSubsets (localM split small Hprev part)
      (localB split small Hprev roots part)).subset ((Fintype.equivFin _) cluster) =
      ((localB split small Hprev roots part).clusters.molecule cluster).particleSet := by
    change ((localB split small Hprev roots part).clusters.molecule
      ((Fintype.equivFin _).symm ((Fintype.equivFin _) cluster))).particleSet = _
    rw [Equiv.symm_apply_apply]
  have globalSubset : (definition57PhysicalClusterSubsets (whole split small) (wholeB split small roots)).subset
      ((Fintype.equivFin _) original) = ((wholeB split small roots).clusters.molecule original).particleSet := by
    change ((wholeB split small roots).clusters.molecule
      ((Fintype.equivFin _).symm ((Fintype.equivFin _) original))).particleSet = _
    rw [Equiv.symm_apply_apply]
  rw [ambientComposedPartialFlowMap_apply_mem hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (whole split small) (wholeB split small roots)) tau.1 initial
      ((Fintype.equivFin _) original) label (globalSubset.symm ▸ globalMem),
    ambientComposedPartialFlowMap_apply_mem hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (localM split small Hprev part) (localB split small Hprev roots part)) tau.1 initial
      ((Fintype.equivFin _) cluster) label (localSubset.symm ▸ localMem)]
  exact partial_value_congr hd positive parameters.Lambda parameters.Gamma _ _
    (globalSubset.trans (same.symm.trans localSubset.symm)) tau.1 initial label _ _

private theorem local_body (part : Part split small Hprev) (initial : Definition51FullConfiguration d N)
    (active : markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial ≠ 0) :
    clusterSupportIndicator (localM split small Hprev part) (localB split small Hprev roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 := by
  intro zero
  apply active
  unfold markedActualComponentLocalWeight
  change _ * (clusterSupportIndicator (localM split small Hprev part) (localB split small Hprev roots part)
    hd positive parameters.Lambda parameters.Gamma tau.1 initial * _) * _ = 0
  rw [zero, zero_mul, mul_zero, zero_mul]

private theorem whole_body (initial : Definition51FullConfiguration d N)
    (active : ∀ part : Part split small Hprev,
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial ≠ 0) :
    clusterSupportIndicator (whole split small) (wholeB split small roots)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 := by
  apply (clusterSupportIndicator_ne_zero_iff _ _ hd positive parameters.Lambda parameters.Gamma tau.1 initial).mpr
  intro cluster
  obtain ⟨⟨part, localCluster⟩, rfl⟩ := (definition514ActualComponentClusterFamilyEquiv (retained split small) Hprev).surjective cluster
  have event := (clusterSupportIndicator_ne_zero_iff _ _ hd positive parameters.Lambda parameters.Gamma tau.1 initial).mp
    (local_body split small Hprev roots hd positive tau part initial (active part)) localCluster
  cases part with
  | none =>
    exact (restrictedActualClusterEvent_iff (whole split small)
      (definition514ActualComponentSet (retained split small) Hprev none)
      (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots none) localCluster
      (markedActualRootedBounds split small roots) hd positive parameters.Lambda parameters.Gamma tau.1 initial).mp event
  | some root =>
    exact (restrictedActualClusterEvent_iff (whole split small)
      (definition514ActualComponentSet (retained split small) Hprev (some root))
      (markedActualRootedDeletion split small roots) (markedActualDeletion split small Hprev roots (some root)) localCluster
      (markedActualRootedBounds split small roots) hd positive parameters.Lambda parameters.Gamma tau.1 initial).mp event

/-- On the complete actual marked support, each block of the original
mixed update is its own independently constructed mixed component update. -/
theorem ae_markedActualWholeUpdate_component_read :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∀ part : Part split small Hprev,
        markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial ≠ 0) →
      ∀ (part : Part split small Hprev) (label : Definition46ParticleLabel N),
        label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet →
        canonicalGeometricUpdate (whole split small) (markedActualRootedDeletion split small roots)
            (markedActualRootedBounds split small roots) hd positive tau tau.1 initial label =
          markedActualComponentUpdate split small Hprev roots hd positive tau part initial label := by
  have wholeCaps := canonicalDeleted_componentCaps_of_exactBounds (whole split small)
    (markedActualRootedDeletion split small roots) parameters (retained split small).2.1.2.2.2.2.1
  have globalHistory := ae_canonicalClusterSupport_geometric_history (whole split small)
    (markedActualRootedDeletion split small roots) (markedActualRootedBounds split small roots)
    hd positive parameters.Lambda parameters.Gamma tau
    (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots))
    (canonicalPhysicalInput_line (whole split small) (markedActualRootedBounds split small roots))
    (canonicalPhysicalInput_quasiMeasurePreserving (whole split small) (markedActualRootedBounds split small roots) d) wholeCaps
  have localHistories := ae_all_iff.mpr (fun part : Part split small Hprev =>
    ae_canonicalClusterSupport_geometric_history (localM split small Hprev part)
      (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
      hd positive parameters.Lambda parameters.Gamma tau
      (canonicalPhysicalInput (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part))
      (canonicalPhysicalInput_line (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part))
      (canonicalPhysicalInput_quasiMeasurePreserving (localM split small Hprev part)
        (markedActualComponentBounds split small Hprev roots part) d)
      (local_caps split small Hprev roots part))
  filter_upwards [globalHistory, localHistories] with initial global localHistory
  intro active part label member
  have first := canonicalGeometricUpdate_eq_partial_of_history (whole split small)
    (markedActualRootedDeletion split small roots) (markedActualRootedBounds split small roots) hd positive tau
    tau.1 initial parameters.Lambda parameters.Gamma
    (global (whole_body split small Hprev roots hd positive tau initial active) tau.1 le_rfl)
  have second := canonicalGeometricUpdate_eq_partial_of_history (localM split small Hprev part)
    (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
    hd positive tau tau.1 initial parameters.Lambda parameters.Gamma
    (localHistory part (local_body split small Hprev roots hd positive tau part initial (active part)) tau.1 le_rfl)
  exact (congrFun first label).trans ((partial_on split small Hprev roots hd positive tau part initial label member).trans
    (congrFun second label).symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
