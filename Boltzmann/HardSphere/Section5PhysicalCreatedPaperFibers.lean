module

public import Boltzmann.HardSphere.Section5PhysicalCreatedPaperReadback
public import Boltzmann.HardSphere.Section5PhysicalClusterProductNullImage

/-!
# Original unsigned raw fibers of the actual paper cluster-product source

On literal paper support, the actual cluster product agrees with the original
AllO replay. Both supported maps send arbitrary input null sets to output
null sets: the product uses every cluster's genuine finite collision path,
including exceptional inputs where a mixed reduction is unavailable.
Finite original replay predecessors then give the fiber comparison on one
output conull set for ALL real densities. The original full physical carrier,
actual product endpoint and existing total PAPER multiplier are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open Section5OriginalAllOReplayNaturality Section5OriginalUnsignedOperatorNaturality
open scoped NNReal
noncomputable section

/-- The SAME physical cluster product with the EXISTING literal PAPER
multiplier has the original unsigned mixed-operator fibers, on one physical
output AE set for every density. No flow equality, certified full-flow order
event, source restriction or universal summability premise is supplied. -/
theorem ae_definition510PhysicalCreatedPaper_originalUnsigned_fibers_and_summable
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (indexing : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := fun initial =>
      definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output} =>
          |indicator initial.1 * density initial.1|) ∧
        (∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          indicator initial.1 * density initial.1) =
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => indicator (chart.symm initial) * density (chart.symm initial)) (chart output) := by
  dsimp only
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let indicator := fun initial =>
    definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
  let trajectory := definition57PhysicalClusterProductTrajectory M boundary.toExactBoundary truncated
  let physicalFlow := definition51AmbientComposedPartialFlowMap truncated.partialDynamics
    (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1
  let product := fun initial => trajectory (chart.symm initial)
  let replay := originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
  let first := fun initial => replay initial tau.1
  let second := fun initial => product initial tau.1
  let support := {initial | indicator (chart.symm initial) ≠ 0}
  let replaySupport := {initial | ∃ actual : AssociatedTopologicalReduction target.1.data epsilon
    (replay initial) tau.1, actual.lineParticleEquiv = Identity.equivFin}
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have queryIn : tau.1 ∈ associatedReductionTimeWindow target.1.data tau.1 :=
    ⟨zero_le, horizon.symm.le⟩
  have initialized (initial : Configuration d target.1.data.incidence.lineCount) : product initial 0 = initial :=
    (definition510PhysicalCreatedClusterProduct_zero target truncated boundary (chart.symm initial)).trans
      (chart.apply_symm_apply initial)
  have replayZero (initial : Configuration d target.1.data.incidence.lineCount) : replay initial 0 = initial := by
    funext particle
    unfold replay originalAllOReplay
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact boundary.clusters.globalDeletion.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply
      initial particle
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have good : ∀ᵐ initial : Configuration d target.1.data.incidence.lineCount ∂volume,
      (initial ∈ support ∩ replaySupport ↔ initial ∈ support) ∧
        (initial ∈ support ∩ replaySupport → first initial = second initial) := by
    filter_upwards [(preserving.symm chart).quasiMeasurePreserving.ae
      (ae_definition510PhysicalCreatedPaper_originalAllO_readback hd positive tau truncated target)]
      with initial readback
    have supported (active : initial ∈ support) :
        (∃ actual : AssociatedTopologicalReduction target.1.data epsilon (replay initial) tau.1,
          actual.lineParticleEquiv = Identity.equivFin) ∧ first initial = second initial := by
      have supportedRead := readback indexing active
      have chartEq : chart (chart.symm initial) = initial := chart.apply_symm_apply initial
      change ∃ actual : AssociatedTopologicalReduction target.1.data epsilon
          (replay (chart (chart.symm initial))) tau.1,
        actual.lineParticleEquiv = Identity.equivFin ∧
          ∀ query ≤ tau.1, replay (chart (chart.symm initial)) query =
            product initial query at supportedRead
      rw [chartEq] at supportedRead
      obtain ⟨actual, named, history⟩ := supportedRead
      exact ⟨⟨actual, named⟩, history tau.1 le_rfl⟩
    exact ⟨⟨fun active => active.1, fun active => ⟨active, (supported active).1⟩⟩,
      fun active => (supported active.1).2⟩
  have compare := ae_raw_fibers_of_supported_null_images
    first second (support ∩ replaySupport) support good
    (by
      intro bad badNull
      have nullImage := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1 tau.1 queryIn bad badNull
      apply measure_mono_null _ nullImage
      rintro output ⟨initial, ⟨inBad, _, actual, _⟩, rfl⟩
      refine ⟨replay initial, actual, ?_, rfl⟩
      rw [replayZero]
      exact inBad)
    (by
      intro bad badNull
      have nullImage := volume_definition57PhysicalClusterProduct_supported_image_eq_zero
        M boundary.toExactBoundary truncated (lt_of_lt_of_le (by decide : 0 < 2) hd)
        positive tau.1 ⟨zero_le, le_rfl⟩ bad badNull
      apply measure_mono_null _ nullImage
      rintro output ⟨initial, ⟨inBad, active⟩, rfl⟩
      obtain ⟨_, clusters, _⟩ := definition57ExactTotalPaperIndicatorProduct_support
        truncated M boundary.toExactBoundary (chart.symm initial) indexing active
      refine ⟨chart.symm initial, clusters, ?_, rfl⟩
      change product initial 0 ∈ bad
      rw [initialized]
      exact inBad)
    (by
      intro output
      apply (finite_associatedReduction_physicalQuery_predecessors tau.1 tau.1 queryIn output).subset
      rintro initial ⟨atOutput, _, actual, _⟩
      exact ⟨replay initial, actual, replayZero initial, atOutput⟩)
  filter_upwards [preserving.quasiMeasurePreserving.ae compare] with output comparison
  intro density
  let weighted := fun initial => indicator (chart.symm initial) * density (chart.symm initial)
  have sourceWeight : support.indicator weighted = weighted := by
    funext initial
    by_cases active : initial ∈ support
    · exact Set.indicator_of_mem active weighted
    · have zero : indicator (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_of_notMem active, weighted, zero, zero_mul]
  have targetWeight : (support ∩ replaySupport).indicator weighted = replaySupport.indicator weighted := by
    funext initial
    by_cases active : initial ∈ support
    · simp only [Set.indicator_apply, Set.mem_inter_iff, active, true_and]
      rfl
    · have zero : indicator (chart.symm initial) = 0 := not_not.mp active
      simp only [Set.indicator_apply, Set.mem_inter_iff, active, false_and,
        weighted, zero, zero_mul, ite_self]
  have compared := (comparison.1 weighted).2.2
  have sourceSum := congrArg (fun weight : Configuration d target.1.data.incidence.lineCount → ℝ =>
    ∑' initial : {initial // second initial = chart output}, weight initial.1) sourceWeight
  have targetSum := congrArg (fun weight : Configuration d target.1.data.incidence.lineCount → ℝ =>
    ∑' initial : {initial // first initial = chart output}, weight initial.1) targetWeight
  have plainCompared := targetSum.symm.trans (compared.trans sourceSum)
  have flowChart (initial : Definition51FullConfiguration d N) :
      chart (physicalFlow initial) = trajectory initial tau.1 :=
    definition510PhysicalCreatedCanonicalInputEquiv_clusterProduct target truncated boundary initial tau.1
  let fibers : {initial // physicalFlow initial = output} ≃
      {initial // second initial = chart output} :=
    { toFun := fun initial => ⟨chart initial.1, by
        change trajectory (chart.symm (chart initial.1)) tau.1 = chart output
        rw [chart.symm_apply_apply]
        exact (flowChart initial.1).symm.trans (congrArg chart initial.2)⟩
      invFun := fun initial => ⟨chart.symm initial.1, by
        apply chart.injective
        exact (flowChart (chart.symm initial.1)).trans initial.2⟩
      left_inv := fun initial => Subtype.ext (chart.symm_apply_apply initial.1)
      right_inv := fun initial => Subtype.ext (chart.apply_symm_apply initial.1) }
  have sourceEq : (∑' initial : {initial // physicalFlow initial = output},
      indicator initial.1 * density initial.1) =
      ∑' initial : {initial // second initial = chart output}, weighted initial.1 := by
    simpa only [fibers, Equiv.coe_fn_mk, weighted, MeasurableEquiv.symm_apply_apply] using
      fibers.tsum_eq (fun initial => weighted initial.1)
  constructor
  · have normalized : Summable (fun initial : {initial // second initial = chart output} =>
        |weighted initial.1|) := by
      apply ((comparison.1 weighted).2.1).congr
      intro initial
      by_cases active : initial.1 ∈ support
      · exact Set.indicator_of_mem active (fun current => |weighted current|)
      · have zero : indicator (chart.symm initial.1) = 0 := not_not.mp active
        simp only [Set.indicator_of_notMem active, weighted, zero, zero_mul, abs_zero]
    simpa only [Function.comp_def, fibers, Equiv.coe_fn_mk, weighted, MeasurableEquiv.symm_apply_apply] using
      normalized.comp_injective fibers.injective
  apply sourceEq.trans
  change (∑' initial : {initial // second initial = chart output}, weighted initial.1) =
    ∑' initial : {initial // replay initial (associatedTransportTime target.1.data tau.1) = chart output},
      replaySupport.indicator weighted initial.1
  rw [horizon]
  exact plainCompared.symm

/-- Equality-only readback of the SAME literal physical PAPER source fibers.
The companion theorem also supplies their absolute summability. -/
theorem ae_definition510PhysicalCreatedPaper_originalUnsigned_fibers
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (indexing : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := fun initial =>
      definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          indicator initial.1 * density initial.1) =
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => indicator (chart.symm initial) * density (chart.symm initial)) (chart output) := by
  filter_upwards [ae_definition510PhysicalCreatedPaper_originalUnsigned_fibers_and_summable
    hd positive tau truncated target indexing] with output result
  intro density
  exact (result density).2

end
end Boltzmann.HardSphere
