module

public import Boltzmann.HardSphere.Section5ActualProductTransferIntegral
public import Boltzmann.HardSphere.Section5ActualPenroseInputIntegrability

/-!
# Integrability of genuine canonical geometric output on BODY support

The established closed geometric-history comparison identifies the original
geometric update with the actual disjoint T product precisely on BODY.
Both actual null-image laws transport this comparison to complete raw output
fibers. Joint L1 of the actual product then gives genuine geometric output L1.
No global geometric-map measurability or alternative replay is asserted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth)
  (caps : (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)

include caps

/-- One original output conull set compares all BODY-supported weighted
canonical operators with the actual disjoint product, retaining all raw fibers. -/
theorem ae_canonicalWeightedOperator_eq_actualProduct
    (weight : Definition51FullConfiguration d N → ℝ)
    (supported : ∀ initial, weight initial ≠ 0 →
      clusterSupportIndicator M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)
        hd positive Lambda Gamma tau.1 initial ≠ 0) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
          (fun initial => weight initial * density initial) output =
        phaseFiberSumReal (ambientComposedPartialFlowMap hd positive Lambda Gamma
          (definition57PhysicalClusterSubsets M
            (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)) tau.1)
          (fun initial => weight initial * density initial) output := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let first := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  let second := ambientComposedPartialFlowMap hd positive Lambda Gamma (definition57PhysicalClusterSubsets M boundary) tau.1
  let support := {initial | weight initial ≠ 0}
  have histories := ae_canonicalClusterSupport_geometric_history M deleted bounds hd positive Lambda Gamma tau
    (canonicalPhysicalInput M bounds) (canonicalPhysicalInput_line M bounds)
    (canonicalPhysicalInput_quasiMeasurePreserving M bounds d) caps
  have good : ∀ᵐ initial ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → first initial = second initial) := by
    filter_upwards [histories] with initial history
    refine ⟨Iff.rfl, fun active => ?_⟩
    exact canonicalGeometricUpdate_eq_partial_of_history M deleted bounds hd positive tau tau.1 initial
      Lambda Gamma (history (supported initial active) tau.1 le_rfl)
  have finite (output : Definition51FullConfiguration d N) :
      {initial | first initial = output ∧ initial ∈ support}.Finite :=
    (canonicalGeometricUpdate_finite_fiber M deleted bounds hd positive tau tau.1 output).subset
      (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    first second support support good
    (fun bad null => canonicalGeometricUpdate_null_image M deleted bounds hd positive tau tau.1 _
      (measure_mono_null Set.inter_subset_left null))
    (fun bad null => actualComposedPartialFlow_null_image hd positive Lambda Gamma
      (definition57PhysicalClusterSubsets M boundary) tau.1 _ (measure_mono_null Set.inter_subset_left null))
    finite] with output raw
  intro density
  have indicator : support.indicator (fun initial => weight initial * density initial) =
      (fun initial => weight initial * density initial) := by
    funext initial
    by_cases active : weight initial ≠ 0
    · exact Set.indicator_of_mem active _
    · rw [Set.indicator_of_notMem active, not_not.mp active, zero_mul]
  have same := (raw.1 (fun initial => weight initial * density initial)).2.2
  rw [indicator] at same
  exact same

/-- Joint integrable BODY-supported input gives L1 of the genuine canonical
geometric output and its exact signed integral. -/
theorem integrable_integral_canonicalWeightedOperator
    (capPositive : 1 ≤ Lambda) (weight density : Definition51FullConfiguration d N → ℝ)
    (supported : ∀ initial, weight initial ≠ 0 →
      clusterSupportIndicator M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)
        hd positive Lambda Gamma tau.1 initial ≠ 0)
    (weightedL1 : Integrable (fun initial => weight initial * density initial) volume) :
    Integrable (phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
      (fun initial => weight initial * density initial)) volume ∧
      (∫ output, phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
        (fun initial => weight initial * density initial) output) =
          ∫ initial, weight initial * density initial := by
  have laws := integrable_integral_actualComposedPartialOperator hd positive Lambda Gamma
    (definition57PhysicalClusterSubsets M
      (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective))
    tau.1 capPositive _ weightedL1
  have same := (ae_canonicalWeightedOperator_eq_actualProduct M deleted bounds hd positive Lambda Gamma tau caps
    weight supported).mono (fun _ equality => equality density)
  exact ⟨laws.1.congr (Filter.EventuallyEq.symm same), (integral_congr_ae same).trans laws.2⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
