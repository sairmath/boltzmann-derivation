module

public import Boltzmann.HardSphere.Section5ActualAESourceNullImage
public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality

/-!
# Complete actual source weights on a common geometric output domain

The actual cluster product and the selected geometric trajectory agree on
the original source support almost everywhere initially. Both supported
forward null images are proved, and the existing finite Alexander fibers
supply absolute summability. The original raw fibers therefore agree on ONE
output conull set before every real density, with the complete source weight.

The target here is explicitly the weighted RAW geometric endpoint fiber.
No original mixed-reduction indicator is inserted or declared redundant.
Identification with Definition 3.22 or the full Penrose expansion needs the
separate original mixed-support proof. No source integrability or infinite
source-class interchange is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open Section5OriginalUnsignedOperatorNaturality
open scoped NNReal

noncomputable section

/-- A weight supported by the actual BODY cluster factor has equal and
absolutely summable original raw endpoint sums on one physical OUTPUT conull
set before all densities. Actual closed history is derived from C1003, and
both supported null images are proved. No flow identity is assumed. -/
theorem ae_physicalCreatedWeight_geometric_raw_fibers_of_topological
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (weight : Definition51FullConfiguration d N → ℝ)
    (supported : ∀ initial, weight initial ≠ 0 →
      Topological.clusterSupportIndicator
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary
        hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let product := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query
    let geometric := fun initial => geometricTrajectory boundary.clusters.globalDeletion
      Identity.equivFin hd positive tau initial query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // product initial = output} =>
          |weight initial.1 * density initial.1|) ∧
        Summable (fun initial : {initial // geometric initial = chart output} =>
          |weight (chart.symm initial.1) * density (chart.symm initial.1)|) ∧
        (∑' initial : {initial // product initial = output}, weight initial.1 * density initial.1) =
          ∑' initial : {initial // geometric initial = chart output},
            weight (chart.symm initial.1) * density (chart.symm initial.1) := by
  dsimp only
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let trajectory := physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
    parameters.Lambda parameters.Gamma
  let physicalFlow := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query
  let first := fun initial => geometricTrajectory boundary.clusters.globalDeletion
    Identity.equivFin hd positive tau initial query
  let second := fun initial => trajectory (chart.symm initial) query
  let support := {initial | weight (chart.symm initial) ≠ 0}
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have good : ∀ᵐ initial : Configuration d target.1.data.incidence.lineCount ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧
        (initial ∈ support → first initial = second initial) := by
    filter_upwards [(preserving.symm chart).quasiMeasurePreserving.ae
      (Topological.ae_physicalCreatedClusterSupport_geometric_history hd positive tau target)] with initial history
    refine ⟨Iff.rfl, fun active => ?_⟩
    have result := history (supported _ active) query bounded
    change first (chart (chart.symm initial)) = second initial at result
    rw [chart.apply_symm_apply] at result
    exact result
  have compare := ae_raw_fibers_of_supported_null_images first second support support good
    (by
      intro bad badNull
      exact volume_image_alexanderModifiedFlow_of_null hd positive
        (allOGeometricGoverning boundary.clusters.globalDeletion Identity.equivFin tau) query
        (measure_mono_null Set.inter_subset_left badNull))
    (by
      intro bad badNull
      have nullImage := volume_physicalClusterProduct_topological_supported_image_eq_zero M boundary.toExactBoundary
        hd positive parameters.Lambda parameters.Gamma query ⟨zero_le, bounded⟩ bad badNull
      apply measure_mono_null ?_ nullImage
      rintro output ⟨initial, ⟨inBad, active⟩, rfl⟩
      have clusterSupport := supported (chart.symm initial) active
      refine ⟨chart.symm initial, (Topological.clusterSupportIndicator_ne_zero_iff M boundary.toExactBoundary
        hd positive parameters.Lambda parameters.Gamma tau.1 _).mp clusterSupport, ?_, rfl⟩
      have initialized := physicalCreatedCanonicalInputEquiv_clusterProduct hd positive target
        (chart.symm initial) 0
      dsimp only at initialized
      rw [ambientComposedPartialFlowMap_zero, chart.apply_symm_apply] at initialized
      rw [← initialized]
      exact inBad)
    (by
      intro output
      apply (finite_fiber_alexanderModifiedFlow hd positive
        (allOGeometricGoverning boundary.clusters.globalDeletion Identity.equivFin tau) query output).subset
      exact fun _ member => member.1)
  filter_upwards [preserving.quasiMeasurePreserving.ae compare] with output comparison
  intro density
  let weighted := fun initial => weight (chart.symm initial) * density (chart.symm initial)
  have weightedSupport : support.indicator weighted = weighted := by
    funext initial
    by_cases active : initial ∈ support
    · exact Set.indicator_of_mem active weighted
    · have zero : weight (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_of_notMem active, weighted, zero, zero_mul]
  have absoluteSupport : support.indicator (fun initial => |weighted initial|) =
      fun initial => |weighted initial| := by
    funext initial
    by_cases active : initial ∈ support
    · exact Set.indicator_of_mem active _
    · have zero : weight (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_of_notMem active, weighted, zero, zero_mul, abs_zero]
  have firstSum : Summable (fun initial : {initial // first initial = chart output} =>
      |weighted initial.1|) :=
    ((comparison.1 weighted).1).congr (fun initial => congrFun absoluteSupport initial.1)
  have secondSum : Summable (fun initial : {initial // second initial = chart output} =>
      |weighted initial.1|) :=
    ((comparison.1 weighted).2.1).congr (fun initial => congrFun absoluteSupport initial.1)
  have firstRead := congrArg (fun current : Configuration d target.1.data.incidence.lineCount → ℝ =>
    ∑' initial : {initial // first initial = chart output}, current initial.1) weightedSupport
  have secondRead := congrArg (fun current : Configuration d target.1.data.incidence.lineCount → ℝ =>
    ∑' initial : {initial // second initial = chart output}, current initial.1) weightedSupport
  have compared := firstRead.symm.trans ((comparison.1 weighted).2.2.trans secondRead)
  have flowChart (initial : Definition51FullConfiguration d N) :
      chart (physicalFlow initial) = trajectory initial query :=
    physicalCreatedCanonicalInputEquiv_clusterProduct hd positive target initial query
  let fibers : {initial // physicalFlow initial = output} ≃
      {initial // second initial = chart output} :=
    { toFun := fun initial => ⟨chart initial.1, by
        change trajectory (chart.symm (chart initial.1)) query = chart output
        rw [chart.symm_apply_apply]
        exact (flowChart initial.1).symm.trans (congrArg chart initial.2)⟩
      invFun := fun initial => ⟨chart.symm initial.1, by
        apply chart.injective
        exact (flowChart (chart.symm initial.1)).trans initial.2⟩
      left_inv := fun initial => Subtype.ext (chart.symm_apply_apply initial.1)
      right_inv := fun initial => Subtype.ext (chart.apply_symm_apply initial.1) }
  refine ⟨?_, firstSum, ?_⟩
  · simpa only [Function.comp_def, fibers, Equiv.coe_fn_mk, weighted,
      MeasurableEquiv.symm_apply_apply] using secondSum.comp_injective fibers.injective
  · have sourceEq : (∑' initial : {initial // physicalFlow initial = output},
        weight initial.1 * density initial.1) =
        ∑' initial : {initial // second initial = chart output}, weighted initial.1 := by
      simpa only [fibers, Equiv.coe_fn_mk, weighted, MeasurableEquiv.symm_apply_apply] using
        fibers.tsum_eq (fun initial => weighted initial.1)
    exact sourceEq.trans compared.symm

/-- The earlier complete stronger-event source theorem keeps its original
statement. Its proved strong support implies the body support needed by the
shared actual output-fiber theorem; no proof of fiber transport is repeated. -/
theorem ae_physicalSourceWeight_geometric_raw_fibers
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let weight := physicalSourceWeight hd positive two tau.1 source
    let product := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query
    let geometric := fun initial => geometricTrajectory boundary.clusters.globalDeletion
      Identity.equivFin hd positive tau initial query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // product initial = output} =>
          |weight initial.1 * density initial.1|) ∧
        Summable (fun initial : {initial // geometric initial = chart output} =>
          |weight (chart.symm initial.1) * density (chart.symm initial.1)|) ∧
        (∑' initial : {initial // product initial = output}, weight initial.1 * density initial.1) =
          ∑' initial : {initial // geometric initial = chart output},
            weight (chart.symm initial.1) * density (chart.symm initial.1) := by
  dsimp only
  apply ae_physicalCreatedWeight_geometric_raw_fibers_of_topological hd positive tau
    (definition510Equation525PhysicalForget source) (physicalSourceWeight hd positive two tau.1 source) _ query bounded
  intro initial active
  have paperNonzero := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2
  have support := paperWeight_ne_zero_clusterSupport _ _ hd positive parameters.Lambda parameters.Gamma
    tau.1 initial _ paperNonzero
  have clusters := (clusterSupportIndicator_ne_zero_iff _ _ hd positive parameters.Lambda parameters.Gamma
    tau.1 initial).mp support
  apply (Topological.clusterSupportIndicator_ne_zero_iff _ _ hd positive parameters.Lambda parameters.Gamma
    tau.1 initial).mpr
  intro cluster
  exact actualTopologicalMoleculeEvent_of_footnoteEvent hd positive (clusters cluster)

end

end Boltzmann.HardSphere.Section5ActualAE
