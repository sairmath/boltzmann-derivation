import Boltzmann.HardSphere.Section5ActualAESelectedMixedSupport
import Boltzmann.HardSphere.Section5ActualAESourceGeometricFibers

/-!
# The complete actual physical source reads as the original geometric operator

The original selected mixed support is now proved on full actual source
support. Its failed initial set has a null image under the same geometric
endpoint. Excluding that OUTPUT null set makes the original mixed indicator
equal to one wherever the complete source weight is nonzero in every raw
preimage. The already proved weighted raw-fiber theorem then gives the
literal original unsigned geometric operator on the complete weighted input.

The forest sign is already inside physicalSourceWeight; it is kept exactly
once. This single-source result asserts neither an infinite source-class
interchange nor the full Penrose expansion.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal

noncomputable section

private theorem geometricUnsignedOperator_raw_at_query
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (query : ℝ≥0) (horizon : associatedTransportTime data tau.1 = query)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator deleted labels hd positive tau density output =
      ∑' initial : {initial // geometricTrajectory deleted labels hd positive tau initial query = output},
        (geometricReductionSupport deleted labels hd positive tau).indicator density initial.1 := by
  unfold geometricUnsignedOperator
  rw [horizon]
  have trajectories : geometricAllOTrajectory deleted labels hd positive tau =
      geometricTrajectory deleted labels hd positive tau :=
    funext (geometricAllOTrajectory_eq deleted labels hd positive tau)
  rw [trajectories]

/-- On one physical OUTPUT conull set before every real density, the raw
actual source sum is absolutely summable and equals the ORIGINAL mixed-
indicator geometric unsigned operator on its complete signed source input.
Both the physical raw preimages and the original target indicator remain. -/
theorem ae_physicalSourceWeight_geometricUnsignedOperator
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let weight := physicalSourceWeight hd positive two tau.1 source
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // ambientComposedPartialFlowMap hd positive
            parameters.Lambda parameters.Gamma (definition57PhysicalClusterSubsets M boundary.toExactBoundary)
            tau.1 initial = output} => |weight initial.1 * density initial.1|) ∧
        (∑' initial : {initial // ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          weight initial.1 * density initial.1) =
          geometricUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => weight (chart.symm initial) * density (chart.symm initial)) (chart output) := by
  dsimp only
  let target := definition510Equation525PhysicalForget source
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let weight := physicalSourceWeight hd positive two tau.1 source
  let support := geometricReductionSupport boundary.clusters.globalDeletion Identity.equivFin hd positive tau
  let endpoint := fun initial => geometricTrajectory boundary.clusters.globalDeletion
    Identity.equivFin hd positive tau initial tau.1
  let bad := {initial | weight (chart.symm initial) ≠ 0 ∧ initial ∉ support}
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have badNull : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(preserving.symm chart).quasiMeasurePreserving.ae
      (ae_physicalSourceWeight_geometric_support hd positive tau two source)] with initial good
    rintro ⟨active, absent⟩
    apply absent
    have member := good active
    change chart (chart.symm initial) ∈ support at member
    rwa [chart.apply_symm_apply] at member
  have imageNull : volume (endpoint '' bad) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning boundary.clusters.globalDeletion Identity.equivFin tau) tau.1 badNull
  filter_upwards [ae_physicalSourceWeight_geometric_raw_fibers hd positive two tau source tau.1 le_rfl,
    preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp imageNull)]
    with output raw avoids
  intro density
  refine ⟨(raw density).1, ?_⟩
  let weighted := fun initial => weight (chart.symm initial) * density (chart.symm initial)
  have originalIndicator (initial : {initial // endpoint initial = chart output}) :
      support.indicator weighted initial.1 = weighted initial.1 := by
    by_cases active : weight (chart.symm initial.1) ≠ 0
    · have member : initial.1 ∈ support := by
        by_contra absent
        exact avoids ⟨initial.1, ⟨active, absent⟩, initial.2⟩
      exact Set.indicator_of_mem member weighted
    · have zero : weight (chart.symm initial.1) = 0 := not_not.mp active
      by_cases member : initial.1 ∈ support
      · exact Set.indicator_of_mem member weighted
      · simp only [Set.indicator_of_notMem member, weighted, zero, zero_mul]
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have operatorRead : geometricUnsignedOperator boundary.clusters.globalDeletion
      Identity.equivFin hd positive tau weighted (chart output) =
      ∑' initial : {initial // endpoint initial = chart output}, weighted initial.1 := by
    exact (geometricUnsignedOperator_raw_at_query boundary.clusters.globalDeletion
      Identity.equivFin hd positive tau tau.1 horizon weighted (chart output)).trans
        (tsum_congr originalIndicator)
  exact (raw density).2.2.trans operatorRead.symm

end

end Boltzmann.HardSphere.Section5ActualAE
