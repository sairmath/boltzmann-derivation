module

public import Boltzmann.HardSphere.Section5PhysicalCreatedPaperFibers
public import Boltzmann.HardSphere.Definition529PaperInputMajorants

/-!
# The original unsigned bound for the literal paper cluster-product source

The actual physical cluster product and the existing total PAPER multiplier
have the proved original unsigned fibers. The literal multiplier is zero-one,
so its source block is bounded by the original unsigned mixed operator on the
absolute density. No full-union certified order or universal summability is
used, and one output AE set works for every real density.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5OriginalAllOReplayNaturality Section5OriginalUnsignedOperatorNaturality
open scoped NNReal
noncomputable section

private theorem original_abs_mul_le
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (multiplier density : Configuration d data.incidence.lineCount → ℝ)
    (bounded : ∀ initial, |multiplier initial| ≤ 1)
    (output : Configuration d data.incidence.lineCount) :
    |originalUnsignedOperator deleted labels hd positive tau (fun initial => multiplier initial * density initial) output| ≤
      originalUnsignedOperator deleted labels hd positive tau (fun initial => |density initial|) output := by
  let replay := originalAllOReplay deleted labels hd positive
  let query := associatedTransportTime data tau.1
  let support := {initial | ∃ actual : AssociatedTopologicalReduction data epsilon (replay initial) tau.1,
    actual.lineParticleEquiv = labels}
  have initialized (initial : Configuration d data.incidence.lineCount) : replay initial 0 = initial := by
    funext particle
    unfold replay originalAllOReplay
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle
  have summable : Summable (fun initial : {initial // replay initial query = output} =>
      support.indicator (fun initial => |density initial|) initial.1) := by
    apply (summable_subtype_iff_indicator (s := {initial | replay initial query = output})
      (f := support.indicator (fun initial => |density initial|))).mpr
    apply summable_of_hasFiniteSupport
    apply (finite_associatedReduction_physicalQuery_predecessors tau.1 query ⟨zero_le, le_rfl⟩ output).subset
    intro initial nonzero
    by_cases atOutput : replay initial query = output
    · by_cases active : initial ∈ support
      · obtain ⟨actual, _⟩ := active
        exact ⟨replay initial, actual, initialized initial, atOutput⟩
      · exact False.elim (nonzero (by
          simp only [indicator_apply, mem_ofPred_eq, ite_eq_left atOutput, ite_eq_right active]))
    · exact False.elim (nonzero (by simp only [indicator_apply, mem_ofPred_eq, ite_eq_right atOutput]))
  have pointwise (initial : {initial // replay initial query = output}) :
      ‖support.indicator (fun x => multiplier x * density x) initial.1‖ ≤
        support.indicator (fun x => |density x|) initial.1 := by
    by_cases active : initial.1 ∈ support
    · simp only [indicator_of_mem active, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (bounded initial.1) (abs_nonneg _)).trans_eq (one_mul _)
    · simp only [indicator_of_notMem active, norm_zero, le_refl]
  change |∑' initial : {initial // replay initial query = output},
      support.indicator (fun x => multiplier x * density x) initial.1| ≤
    ∑' initial : {initial // replay initial query = output},
      support.indicator (fun initial => |density initial|) initial.1
  simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded summable.hasSum pointwise

/-- An additional unit-bounded input multiplier is retained before the
SAME raw product transport and bounded using the original unsigned operator. -/
theorem ae_definition510PhysicalCreatedPaper_originalUnsigned_bound_of_multiplier
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (indexing : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target))
    (multiplier : Definition51FullConfiguration d N → ℝ)
    (bounded : ∀ initial, |multiplier initial| ≤ 1) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := fun initial =>
      definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          indicator initial.1 * (multiplier initial.1 * density initial.1)| ≤
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => |density (chart.symm initial)|) (chart output) := by
  dsimp only
  filter_upwards [ae_definition510PhysicalCreatedPaper_originalUnsigned_fibers
    hd positive tau truncated target indexing] with output equality
  intro density
  rw [equality (fun initial => multiplier initial * density initial)]
  simp only [← mul_assoc]
  apply original_abs_mul_le
  intro initial
  rw [abs_mul, abs_of_nonneg (definition57ExactTotalPaperIndicatorProduct_nonneg truncated _ _ _ indexing)]
  exact (mul_le_mul_of_nonneg_right
    (definition57ExactTotalPaperIndicatorProduct_le_one truncated _ _ _ indexing)
    (abs_nonneg _)).trans ((one_mul _).le.trans (bounded _))

/-- The actual PAPER cluster-product source is bounded by the ORIGINAL
unsigned mixed operator, simultaneously for every real density on one
original physical-output conull set. -/
theorem ae_definition510PhysicalCreatedPaper_originalUnsigned_bound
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
        |∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
            (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
          indicator initial.1 * density initial.1| ≤
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => |density (chart.symm initial)|) (chart output) := by
  simpa only [one_mul] using ae_definition510PhysicalCreatedPaper_originalUnsigned_bound_of_multiplier
    hd positive tau truncated target indexing (fun _ => 1) (fun _ => by norm_num)

end
end Boltzmann.HardSphere
