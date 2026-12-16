module

public import Boltzmann.HardSphere.Section5NativePaperHistoryKernel
public import Boltzmann.HardSphere.Section5ActualAEMixedReduction
public import Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport
public import Boltzmann.HardSphere.Section5ActualAESourceGeometricBound

/-!
# The original native paper kernel is bounded by its geometric operator

The existing actual mixed reduction and closed cluster history supply the
original selected geometric support for any qualified one-layer molecule.
The exact canonical paper reader and genuine complementary Fubini then give
native support and bounds. Actual null-image control transports them to
all preimages on one output conull set before every nonnegative density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section
local instance nativeMajorantComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell : ℕ} {parameters : Definition57Parameters}
  (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include clusterBounds

/-- The original full paper support gives the SAME selected geometric
mixed support, for an arbitrary qualified one-layer molecule. -/
theorem ae_canonicalPaperWeight_geometric_support :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ index : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index ≠ 0 →
        canonicalPhysicalInput M bounds initial ∈ geometricReductionSupport deleted Identity.equivFin hd positive tau := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  have preserving := canonicalPhysicalInput_quasiMeasurePreserving M bounds d
  have histories := ae_canonicalClusterSupport_geometric_history M deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau (canonicalPhysicalInput M bounds)
    (canonicalPhysicalInput_line M bounds) preserving
    (canonicalDeleted_componentCaps_of_exactBounds M deleted parameters clusterBounds)
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have selected := Section5SelectedGeometricMixedSupport.ae_actualReduction_selected_geometric_reduction_of_closed_history
    deleted Identity.equivFin hd positive tau lowest
  filter_upwards [ae_canonicalPaperSupport_associatedReduction M deleted bounds M.molecule.labels.injective
    hd positive parameters.Lambda parameters.Gamma tau.1 tau.2, histories, preserving.ae selected]
    with initial mixed history transport
  intro index active
  obtain ⟨actual, particles⟩ := mixed index active
  have named : actual.lineParticleEquiv = Identity.equivFin := by
    apply Equiv.ext
    intro line
    let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    have read := particles edge
    rw [actual.segmentPiece_particle_eq_lineParticle,
      actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at read
    exact read
  have same := history (paperWeight_ne_zero_clusterSupport M boundary hd positive
    parameters.Lambda parameters.Gamma tau.1 initial index active)
  have initialized : physicalClusterProductTrajectory M boundary hd positive parameters.Lambda parameters.Gamma initial 0 =
      canonicalPhysicalInput M bounds initial :=
    (same 0 zero_le).symm.trans (geometricTrajectory_zero deleted Identity.equivFin hd positive tau _)
  have closed : TrajectoryPrefixEquivalent (associatedTransportTime M.molecule.data tau.1)
      (geometricAllOTrajectory deleted Identity.equivFin hd positive tau (canonicalPhysicalInput M bounds initial))
      (physicalClusterProductTrajectory M boundary hd positive parameters.Lambda parameters.Gamma initial) := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    rw [definition57ExactAssociatedTransportTime_eq M tau.1] at bounded
    rw [geometricAllOTrajectory_eq]
    exact same query bounded
  obtain ⟨original, originalNamed, _clocks⟩ := transport _ actual initialized named closed
  exact ⟨original, originalNamed⟩

/-- The complete native paper weight lies in [0,1], and its nonzero inputs
belong to the original selected geometric support, on a native conull set.
The native statement is extracted from complementary Fubini. -/
theorem ae_canonicalNativePaperWeight_geometric_support
    (index : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index initial ∈
        Set.Icc (0 : ℝ) 1 ∧
      (canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index initial ≠ 0 →
        initial ∈ geometricReductionSupport deleted Identity.equivFin hd positive tau) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let chart := canonicalProductCoordinates M bounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have full : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
          (canonicalPhysicalInput M bounds initial) ∈ Set.Icc (0 : ℝ) 1 ∧
      (canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
          (canonicalPhysicalInput M bounds initial) ≠ 0 →
        canonicalPhysicalInput M bounds initial ∈ geometricReductionSupport deleted Identity.equivFin hd positive tau) := by
    filter_upwards [ae_canonicalPaperWeight_geometric_support M deleted bounds clusterBounds hd positive tau,
      ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive parameters.Lambda parameters.Gamma tau.1 index]
      with initial supported read
    have equal := (canonicalNativePaperWeight_readback M deleted bounds hd positive
      parameters.Lambda parameters.Gamma tau index initial).trans read.symm
    rw [equal]
    exact ⟨paperWeight_mem_Icc M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index,
      supported index⟩
  have pulled := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).quasiMeasurePreserving.ae full
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with initial good
  obtain ⟨frozen, read⟩ := good.exists
  have nativeRead : canonicalPhysicalInput M bounds (chart.symm (initial, frozen)) = initial :=
    (canonicalProductCoordinates_fst M bounds _).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply _))
  simpa only [nativeRead] using read

/-- The SAME native complete-paper raw operator is bounded by the original
geometric unsigned operator. One output conull set precedes ALL nonnegative
input densities, including any coupled history section. -/
theorem ae_canonicalNativePaperOperator_geometric_bounds
    (index : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ output : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d M.molecule.data.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        0 ≤ phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
            tau index initial * density initial) output ∧
        phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
            tau index initial * density initial) output ≤
          geometricUnsignedOperator deleted Identity.equivFin hd positive tau density output := by
  let weight := canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let support := geometricReductionSupport deleted Identity.equivFin hd positive tau
  let good := fun initial => weight initial ∈ Set.Icc (0 : ℝ) 1 ∧ (weight initial ≠ 0 → initial ∈ support)
  have badNull : volume {initial | ¬ good initial} = 0 := ae_iff.mp
    (ae_canonicalNativePaperWeight_geometric_support M deleted bounds clusterBounds hd positive tau index)
  have imageNull : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro density nonnegative
  have valid (initial : {initial // flow initial = output}) : good initial.1 := by
    by_contra bad
    exact outside ⟨initial.1, bad, initial.2⟩
  constructor
  · apply tsum_nonneg
    intro initial
    exact mul_nonneg (valid initial).1.1 (nonnegative initial.1)
  have finiteFiber : {initial | flow initial = output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output
  letI : Fintype {initial // flow initial = output} := finiteFiber.fintype
  have flowEq : (fun initial => geometricAllOTrajectory deleted Identity.equivFin hd positive tau initial
      (associatedTransportTime M.molecule.data tau.1)) = flow := by
    funext initial
    rw [geometricAllOTrajectory_eq, definition57ExactAssociatedTransportTime_eq M tau.1]
  change phaseFiberSumReal flow (fun initial => weight initial * density initial) output ≤
    phaseFiberSumReal (fun initial => geometricAllOTrajectory deleted Identity.equivFin hd positive tau initial
      (associatedTransportTime M.molecule.data tau.1)) (support.indicator density) output
  rw [flowEq]
  change (∑' initial : {initial // flow initial = output}, weight initial.1 * density initial.1) ≤
    ∑' initial : {initial // flow initial = output}, support.indicator density initial.1
  simp_rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  have validInput := valid initial
  by_cases active : weight initial.1 ≠ 0
  · rw [Set.indicator_of_mem (validInput.2 active)]
    exact (mul_le_mul_of_nonneg_right validInput.1.2 (nonnegative initial.1)).trans_eq (one_mul _)
  · rw [not_not.mp active, zero_mul]
    by_cases member : initial.1 ∈ support
    · rw [Set.indicator_of_mem member]
      exact nonnegative _
    · rw [Set.indicator_of_notMem member]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
