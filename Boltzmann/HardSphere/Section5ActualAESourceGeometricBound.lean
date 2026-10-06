module

public import Boltzmann.HardSphere.Section5ActualAESourceGeometricOperator

/-!
# Original unsigned geometric bound for the complete actual source

The literal actual paper multiplier is pointwise in [0,1], including its
off-support value. The original AL bound and unit forest sign therefore
bound the complete source weight. The proved original mixed-operator readback
and existing supported-fiber summability give the unsigned bound on one
output conull set before all real densities, with no analytic domain premise.
The body-event consumer uses the same proved norm-domination argument; its
literal event factors are evaluated directly. All earlier statements remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators

noncomputable section

/-- All three original actual paper factors have their literal unit bound
at every input, independently of contact-time genericity or witness choice. -/
theorem paperWeight_mem_Icc
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    paperWeight M boundary hd positive Lambda Gamma tau initial indexing ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases supported : Nonempty
      (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
  · simp only [paperWeight, dite_eq_left supported, paperWeightAtRealization,
      clusterSupportIndicator, definition57PropositionIndicator,
      definition55_finiteIndicatorProduct_eq_indicator_forall, Set.mem_Icc]
    split_ifs <;> norm_num
  · simp only [paperWeight, dite_eq_right supported, Set.mem_Icc]
    norm_num

/-- The complete original actual source weight has absolute value at most
one, retaining its original forest sign and full AL multiplier. -/
theorem physicalSourceWeight_abs_le_one
    {N ell s d : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (two : 2 ≤ parameters.Lambda)
    (tau : ℝ≥0)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) :
    |physicalSourceWeight hd positive two tau source initial| ≤ 1 := by
  let target := definition510Equation525PhysicalForget source
  have paper := paperWeight_mem_Icc
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
    (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary
    hd positive parameters.Lambda parameters.Gamma tau initial
    (definition510PhysicalCreatedPaperOAtomIndexing two target)
  have allowed := allowedNoninteractionMultiplier_mem_Icc
    (definition510Equation525PhysicalUnderlyingBase source.1)
    hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial
  dsimp only [physicalSourceWeight]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg paper.1, abs_of_nonneg allowed.1]
  exact (mul_le_mul_of_nonneg_right paper.2 allowed.1).trans
    ((one_mul _).le.trans allowed.2)

private theorem geometric_abs_mul_le
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (multiplier density : Configuration d data.incidence.lineCount → ℝ)
    (bounded : ∀ initial, |multiplier initial| ≤ 1)
    (output : Configuration d data.incidence.lineCount) :
    |geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => multiplier initial * density initial) output| ≤
      geometricUnsignedOperator deleted labels hd positive tau (fun initial => |density initial|) output := by
  let support := geometricReductionSupport deleted labels hd positive tau
  let endpoint := fun initial => geometricAllOTrajectory deleted labels hd positive tau initial
    (associatedTransportTime data tau.1)
  have summable := summable_geometricSupportedFiber deleted labels hd positive tau
    (fun initial => |density initial|) output
  have pointwise (initial : {initial // endpoint initial = output}) :
      ‖support.indicator (fun current => multiplier current * density current) initial.1‖ ≤
        support.indicator (fun current => |density current|) initial.1 := by
    by_cases active : initial.1 ∈ support
    · simp only [Set.indicator_of_mem active, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (bounded initial.1) (abs_nonneg _)).trans_eq (one_mul _)
    · simp only [Set.indicator_of_notMem active, norm_zero, le_refl]
  change |∑' initial : {initial // endpoint initial = output},
      support.indicator (fun current => multiplier current * density current) initial.1| ≤
    ∑' initial : {initial // endpoint initial = output},
      support.indicator (fun current => |density current|) initial.1
  simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded summable.hasSum pointwise

/-- The complete actual physical source is bounded by the ORIGINAL
unsigned geometric mixed operator on the absolute density, on one original
physical OUTPUT conull set before all densities. -/
theorem ae_physicalSourceWeight_geometricUnsigned_bound
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |∑' initial : {initial // ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1| ≤
          geometricUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => |density (chart.symm initial)|) (chart output) := by
  filter_upwards [ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau source]
    with output readback
  intro density
  rw [(readback density).2]
  apply geometric_abs_mul_le
  intro initial
  exact physicalSourceWeight_abs_le_one hd positive two tau.1 source _

namespace Topological

/-- All three original actual paper factors have their literal unit bound
at every input, independently of contact-time genericity or witness choice. -/
theorem paperWeight_mem_Icc
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    paperWeight M boundary hd positive Lambda Gamma tau initial indexing ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases supported : Nonempty
      (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
  · simp only [paperWeight, dite_eq_left supported, paperWeightAtRealization,
      clusterSupportIndicator, definition57PropositionIndicator,
      definition55_finiteIndicatorProduct_eq_indicator_forall, Set.mem_Icc]
    split_ifs <;> norm_num
  · simp only [paperWeight, dite_eq_right supported, Set.mem_Icc]
    norm_num

/-- The complete original actual source weight has absolute value at most
one, retaining its original forest sign and full AL multiplier. -/
theorem physicalSourceWeight_abs_le_one
    {N ell s d : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (two : 2 ≤ parameters.Lambda)
    (tau : ℝ≥0)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) :
    |physicalSourceWeight hd positive two tau source initial| ≤ 1 := by
  let target := definition510Equation525PhysicalForget source
  have paper := paperWeight_mem_Icc
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
    (definition510PhysicalCreatedCanonicalCarrierBoundary target).toExactBoundary
    hd positive parameters.Lambda parameters.Gamma tau initial
    (definition510PhysicalCreatedPaperOAtomIndexing two target)
  have allowed := allowedNoninteractionMultiplier_mem_Icc
    (definition510Equation525PhysicalUnderlyingBase source.1)
    hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial
  dsimp only [physicalSourceWeight]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg paper.1, abs_of_nonneg allowed.1]
  exact (mul_le_mul_of_nonneg_right paper.2 allowed.1).trans
    ((one_mul _).le.trans allowed.2)

/-- The complete actual physical source is bounded by the ORIGINAL
unsigned geometric mixed operator on the absolute density, on one original
physical OUTPUT conull set before all densities. -/
theorem ae_physicalSourceWeight_geometricUnsigned_bound
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |∑' initial : {initial // ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1| ≤
          geometricUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => |density (chart.symm initial)|) (chart output) := by
  filter_upwards [ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau source]
    with output readback
  intro density
  rw [(readback density).2]
  apply geometric_abs_mul_le
  intro initial
  exact physicalSourceWeight_abs_le_one hd positive two tau.1 source _

end Topological

end

end Boltzmann.HardSphere.Section5ActualAE
