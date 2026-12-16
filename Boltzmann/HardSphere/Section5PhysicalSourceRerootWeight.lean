module

public import Boltzmann.HardSphere.Section5RerootedPaperWeight
public import Boltzmann.HardSphere.Section5PhysicalCreatedRerooting
public import Boltzmann.HardSphere.Section5OriginalSourceFlowBridge

/-!
# Fixed rerooting retains the complete physical source weight and product

Canonical deletion choice is removed using the already proved paper-time
transport. On the literal trace, root changes preserve all paper factors,
the forest sign and the entire original AL multiplier. Physical product
maps agree pointwise because their original particle subsets are unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The complete actual source weight is unchanged under one fixed external
rerooting, including its sign, all paper factors and the entire AL product. -/
theorem ae_physicalSourceWeight_reroot
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive two tau.1 (physicalSourceReroot source roots) initial =
        physicalSourceWeight hd positive two tau.1 source initial := by
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let firstTarget := definition510Equation525PhysicalForget source
  let secondTarget := definition510Equation525PhysicalForget (physicalSourceReroot source roots)
  let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget
  let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget
  let firstBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget
  let secondBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget
  let firstIndex := definition510PhysicalCreatedPaperOAtomIndexing two firstTarget
  let secondIndex := definition510PhysicalCreatedPaperOAtomIndexing two secondTarget
  obtain ⟨schedule, ⟨trace⟩⟩ := source.2.2.2
  let firstBounds := definition510CreationTrace_labelBounds firstM trace
  let firstInjective := definition510CreationTrace_labelInjective firstM trace
  let secondBounds := definition510CreationTrace_labelBounds secondM (trace.reroot roots)
  let secondInjective := definition510CreationTrace_labelInjective secondM (trace.reroot roots)
  have papers : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight secondM secondBoundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial secondIndex =
        paperWeight firstM firstBoundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial firstIndex := by
    filter_upwards [
      ae_canonicalDeletion_paperWeight_eq firstM firstBoundary.clusters.globalDeletion trace.allODeletedCMolecule
        firstBounds firstInjective trace.target_labelSet_eq_full hd positive parameters.Lambda parameters.Gamma tau.1 firstIndex,
      ae_canonicalDeletion_paperWeight_eq secondM secondBoundary.clusters.globalDeletion (trace.reroot roots).allODeletedCMolecule
        secondBounds secondInjective (trace.reroot roots).target_labelSet_eq_full hd positive parameters.Lambda parameters.Gamma tau.1 secondIndex,
      ae_creationTrace_reroot_paperWeight_eq base firstM trace roots hd positive parameters.Lambda parameters.Gamma tau firstIndex secondIndex]
      with initial firstRead secondRead rerootRead
    have firstEq := definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels firstTarget firstBounds
    have secondEq := definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels secondTarget secondBounds
    change paperWeight _ _ _ _ _ _ _ _ _ = paperWeight _ _ _ _ _ _ _ _ _
    rw [firstEq, secondEq]
    exact secondRead.trans (rerootRead.trans firstRead.symm)
  filter_upwards [papers] with initial paperRead
  change (-1 : ℝ) ^ source.2.1.1.card *
      paperWeight secondM secondBoundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial secondIndex *
      allowedNoninteractionMultiplier (rerootFullC base roots) hd positive parameters.Lambda parameters.Gamma tau.1 s_le_N two source.2.1 initial =
    (-1 : ℝ) ^ source.2.1.1.card *
      paperWeight firstM firstBoundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial firstIndex *
      allowedNoninteractionMultiplier base hd positive parameters.Lambda parameters.Gamma tau.1 s_le_N two source.2.1 initial
  rw [paperRead, allowedNoninteractionMultiplier_reroot base roots hd positive parameters.Lambda parameters.Gamma
    tau.1 s_le_N two source.2.1 initial]

/-- Original canonical component products use the same physical subsets
after rerooting, at every input and time. -/
theorem originalComponentProduct_reroot
    (base : Definition55FullOneLayerCMolecule N ell) (roots : Finset ℕ)
    (Lambda Gamma : ℕ) (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition55CanonicalIndexedComponentFamily (rerootFullC base roots)).particleSubsets query initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition55CanonicalIndexedComponentFamily base).particleSubsets query initial := by
  apply product_reindex hd positive Lambda Gamma _ _ (Equiv.refl _) _ query initial
  intro index
  rfl

/-- The original actual cluster product is pointwise unchanged by the
root-marker change, using the existing source-to-base product readback. -/
theorem physicalSource_clusterProduct_reroot
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    let firstTarget := definition510Equation525PhysicalForget source
    let secondTarget := definition510Equation525PhysicalForget (physicalSourceReroot source roots)
    ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
          (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) query initial =
      ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
          (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) query initial := by
  dsimp only
  rw [physicalSource_clusterProduct_eq_originalComponents (physicalSourceReroot source roots) hd positive query initial,
    physicalSource_clusterProduct_eq_originalComponents source hd positive query initial]
  exact originalComponentProduct_reroot hd positive
    (definition510Equation525PhysicalUnderlyingBase source.1) roots parameters.Lambda parameters.Gamma query initial

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
