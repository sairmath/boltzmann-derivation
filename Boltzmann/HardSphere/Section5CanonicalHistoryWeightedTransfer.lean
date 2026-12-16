module

public import Boltzmann.HardSphere.Section5ActualHistoryProductTransfer
public import Boltzmann.HardSphere.Section5FullErrorOutputIntegrability

/-!
# Original weighted canonical transfer with frozen histories

The density-independent actual BODY readback is pulled to the history
product, and the complete raw fibers are identified exactly. Actual joint
transfer supplies joint output L1. The original paper weight supplies its
own measurability, bound, support and cluster caps; only joint input L1
remains. This does not identify an iterated source kernel with this operator.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem history_fiber {X R : Type*} (flow : X → X)
    (density : X × R → ℝ) (output : X × R) :
    phaseFiberSumReal (fun initial : X × R => (flow initial.1, initial.2)) density output =
      phaseFiberSumReal flow (fun initial => density (initial, output.2)) output.1 := by
  let fibers : {initial : X × R // (flow initial.1, initial.2) = output} ≃
      {initial : X // flow initial = output.1} := {
    toFun := fun initial => ⟨initial.1.1, congrArg Prod.fst initial.2⟩
    invFun := fun initial => ⟨(initial.1, output.2), Prod.ext initial.2 rfl⟩
    left_inv := fun initial => Subtype.ext (Prod.ext rfl (congrArg Prod.snd initial.2).symm)
    right_inv := fun initial => Subtype.ext rfl }
  rw [phaseFiberSumReal, phaseFiberSumReal, ← fibers.tsum_eq]
  apply tsum_congr
  intro initial
  change density initial.1 = density (initial.1.1, output.2)
  have second := congrArg (fun paired : X × R => paired.2) initial.2
  exact congrArg density (show initial.1 = (initial.1.1, output.2) from Prod.ext rfl second)

/-- The original BODY-supported canonical raw operator transfers jointly
integrable weighted input while keeping all history coordinates fixed.
The support comparison is uniform before every history section density. -/
theorem integrable_integral_canonicalWeightedHistoryOperator
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth)
    (caps : (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    (capPositive : 1 ≤ Lambda)
    (weight : Definition51FullConfiguration d N → ℝ)
    (supported : ∀ initial, weight initial ≠ 0 →
      clusterSupportIndicator M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)
        hd positive Lambda Gamma tau.1 initial ≠ 0)
    (density : Definition51FullConfiguration d N × R → ℝ)
    (weightedL1 : Integrable (fun initial => weight initial.1 * density initial)) :
    let weighted := fun initial : Definition51FullConfiguration d N × R => weight initial.1 * density initial
    let update := fun initial : Definition51FullConfiguration d N × R =>
      (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1 initial.1, initial.2)
    Integrable (phaseFiberSumReal update weighted) ∧
      (∫ output, phaseFiberSumReal update weighted output) = ∫ initial, weighted initial := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let subsets := definition57PhysicalClusterSubsets M boundary
  let first := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  let second := ambientComposedPartialFlowMap hd positive Lambda Gamma subsets tau.1
  let weighted := fun initial : Definition51FullConfiguration d N × R => weight initial.1 * density initial
  have laws := integrable_integral_actualComposedHistoryOperator hd positive Lambda Gamma
    subsets capPositive tau.1 weighted weightedL1
  have same : (fun output : Definition51FullConfiguration d N × R =>
      phaseFiberSumReal (fun initial : Definition51FullConfiguration d N × R =>
        (first initial.1, initial.2)) weighted output) =ᵐ[volume]
      (fun output => phaseFiberSumReal (fun initial : Definition51FullConfiguration d N × R =>
        (second initial.1, initial.2)) weighted output) := by
    have readback := ae_canonicalWeightedOperator_eq_actualProduct M deleted bounds
      hd positive Lambda Gamma tau caps weight supported
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (Definition51FullConfiguration d N)))
      (ν := (volume : Measure R))).ae readback] with output read
    rw [history_fiber, history_fiber]
    exact read (fun initial => density (initial, output.2))
  exact ⟨laws.1.congr same.symm, (integral_congr_ae same).trans laws.2⟩

/-- The full original chronological paper weight supplies the joint
measurable bounded multiplier and BODY support internally. Every genuine
joint input density therefore has a joint L1 weighted canonical output.
All original contact-order and overlap factors are retained. -/
theorem integrable_integral_canonicalPaperHistoryOperator
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (density : Definition51FullConfiguration d N × R → ℝ) (inputL1 : Integrable density) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    let weighted := fun initial : Definition51FullConfiguration d N × R =>
      paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial.1 index * density initial
    let kernel := fun output : Definition51FullConfiguration d N × R =>
      phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
        (fun initial => weighted (initial, output.2)) output.1
    Integrable kernel ∧ (∫ output, kernel output) = ∫ initial, weighted initial := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let weight := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
  have weightedL1 : Integrable (fun initial : Definition51FullConfiguration d N × R =>
      weight initial.1 * density initial) := by
    apply inputL1.bdd_mul
      (aemeasurable_actualPaperWeight M boundary hd positive parameters.Lambda parameters.Gamma
        capPositive tau index).comp_fst.aestronglyMeasurable (c := 1)
    filter_upwards [] with initial
    have bound := paperWeight_mem_Icc M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial.1 index
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg bound.1).trans_le bound.2)
  have laws := integrable_integral_canonicalWeightedHistoryOperator M deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau
    (canonicalDeleted_componentCaps_of_exactBounds M deleted parameters clusterBounds) capPositive weight
    (fun initial active => paperWeight_ne_zero_clusterSupport M boundary hd positive
      parameters.Lambda parameters.Gamma tau.1 initial index active) density weightedL1
  let flow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  have kernelEq : phaseFiberSumReal
      (fun initial : Definition51FullConfiguration d N × R => (flow initial.1, initial.2))
      (fun initial => weight initial.1 * density initial) =
      (fun output : Definition51FullConfiguration d N × R => phaseFiberSumReal flow
        (fun initial => weight initial * density (initial, output.2)) output.1) :=
    funext (history_fiber flow (fun initial => weight initial.1 * density initial))
  have same := Filter.Eventually.of_forall (f := ae (volume : Measure (Definition51FullConfiguration d N × R)))
    (fun output => congrFun kernelEq output)
  exact ⟨laws.1.congr same, (integral_congr_ae same).symm.trans laws.2⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
