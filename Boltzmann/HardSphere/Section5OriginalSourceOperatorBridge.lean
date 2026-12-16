module

public import Boltzmann.HardSphere.Section5OriginalSourceFlowBridge
public import Boltzmann.HardSphere.Section5OriginalForestClassOperator
public import Boltzmann.HardSphere.Section5TopologicalCreatedClassSum

/-!
# The complete physical source operator on the original component fibers

On nonzero full source weight, the old component BODY bridge applies.
Both supported null-image laws transport that equality to all raw output
fibers, before arbitrary densities. No factor or original preimage is dropped.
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

/-- Every actual source class reads on its original base's geometric
component fibers, on one output conull set before all densities. -/
theorem ae_physicalSourceClassOperator_eq_originalGeometricRaw
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let base := definition510Equation525PhysicalUnderlyingBase source.1
    let product := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass source) density output =
          ∑' initial : {initial // product initial = output},
            physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1 := by
  dsimp only
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let family := definition55CanonicalIndexedComponentFamily base
  let geometric := componentGeometricProductFlow hd positive tau family tau.1
  let target := definition510Equation525PhysicalForget source
  let physical := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
      (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary) tau.1
  let weight := physicalSourceWeight hd positive two tau.1 source
  let support := {initial | weight initial ≠ 0}
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧
        (initial ∈ support → geometric initial = physical initial) := by
    filter_upwards [ae_componentPartialProduct_eq_geometricProduct hd positive tau family
      parameters.Lambda parameters.Gamma (by omega : 1 ≤ parameters.Lambda)] with initial bridge
    refine ⟨Iff.rfl, ?_⟩
    intro active
    have forestActive := active
    change physicalSourceWeight hd positive two tau.1 source initial ≠ 0 at forestActive
    rw [physicalSourceWeight_ne_zero_eq_forestWeight hd positive two tau source initial active] at forestActive
    have components := (actualPenroseForestWeight_ne_zero_support base hd positive tau s_le_N two
      source.2.1 forestActive).1
    exact (bridge components tau.1 le_rfl).symm.trans
      (physicalSource_clusterProduct_eq_originalComponents source hd positive tau.1 initial).symm
  have geometricNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (geometric '' (bad ∩ support)) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau family tau.1 _
      (measure_mono_null Set.inter_subset_left null)
  have physicalNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (physical '' (bad ∩ support)) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two source tau.1 tau.1
      ⟨zero_le, le_rfl⟩ bad null
  have finiteGeometric (output : Definition51FullConfiguration d N) :
      {initial | geometric initial = output ∧ initial ∈ support}.Finite :=
    (finite_componentGeometricProduct_fiber hd positive tau family tau.1 output).subset (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    geometric physical support support good geometricNull physicalNull finiteGeometric,
    ae_physicalSourceClassOperator_eq_raw hd positive two tau source] with output comparison raw
  intro density
  have supportedDensity : support.indicator (fun initial => weight initial * density initial) =
      fun initial => weight initial * density initial := by
    funext initial
    by_cases active : weight initial = 0
    · simp [support, active]
    · exact Set.indicator_of_mem active _
  have sums := (comparison.1 (fun initial => weight initial * density initial)).2.2
  rw [supportedDensity] at sums
  exact (raw density).2.trans sums.symm

/-- Each original forest-class operator is exactly the existing physical
created-class operator on its trace mask, at one output AE set. -/
theorem ae_originalForestCreatedClassOperator_eq_masked
    (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base.1)
      s_le_N parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        originalForestCreatedClassOperator base hd positive two tau forest cls density output =
          if originalForestCreatedClassHasTrace base.1 forest cls then
            physicalCreatedClassOperator hd positive two tau cls density output else 0 := by
  by_cases member : originalForestCreatedClassHasTrace base.1 forest cls
  · obtain ⟨target, targetClass⟩ := member
    let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
      ⟨base.1, forest, target⟩
    let product := componentGeometricProductFlow hd positive tau
      (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase base.1)) tau.1
    let good := fun initial => originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial =
      physicalSourceWeight hd positive two tau.1 source initial
    have goodAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, good initial := by
      filter_upwards [ae_originalForestCreatedClassWeight_read (s_le_N := s_le_N) hd positive two tau.1 base.1] with initial read
      dsimp only [good]
      rw [← targetClass]
      exact read forest target
    have null : volume (product '' {initial | ¬ good initial}) = 0 :=
      volume_componentGeometricProduct_image_eq_zero hd positive tau _ tau.1 _ (ae_iff.mp goodAE)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null,
      ae_physicalSourceClassOperator_eq_originalGeometricRaw hd positive two tau source,
      ae_physicalClassOperators_source_created (N := N) (ell := ell) (s_le_N := s_le_N) hd positive two tau]
      with output outside raw classes
    intro density
    rw [ite_eq_left ⟨target, targetClass⟩]
    calc
      _ = ∑' initial : {initial // product initial = output},
          physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1 := by
        apply tsum_congr
        intro initial
        have inputGood : good initial.1 := by
          by_contra bad
          exact outside ⟨initial.1, bad, initial.2⟩
        rw [inputGood]
      _ = _ := by
        rw [← raw density, classes]
        change physicalCreatedClassOperator hd positive two tau
          (definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget source)) density output = _
        rw [targetClass]
  · filter_upwards [] with output
    intro density
    simp [originalForestCreatedClassOperator, originalForestCreatedClassWeight, member]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
