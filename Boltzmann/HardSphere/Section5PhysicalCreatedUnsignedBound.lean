module

public import Boltzmann.HardSphere.Section5PhysicalCreatedIndicatorReadback

/-!
# Bounding the actual truncated created-source fiber by the original operator

The existing complete (5.10) multiplier is a product of literal zero-one
factors. The actual-source fiber readback and finite actual predecessors
therefore bound the absolute source block by the genuine original mixed
unsigned operator on the absolute density. Every original physical input
and the original piece support remain present. No flow equality, new
weight, integrability or universal fiber-summability premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5OriginalAllOReplayNaturality Section5OriginalUnsignedOperatorNaturality
open scoped NNReal
noncomputable section

private theorem binary_mul {a b : ℝ} (first : a = 0 ∨ a = 1) (second : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> norm_num

private theorem binary_product {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (binary : ∀ i, f i = 0 ∨ f i = 1) : (∏ i, f i) = 0 ∨ (∏ i, f i) = 1 := by
  by_cases allOne : ∀ i, f i = 1
  · exact Or.inr (Finset.prod_eq_one (fun i _ => allOne i))
  · push Not at allOne
    obtain ⟨i, notOne⟩ := allOne
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) ((binary i).resolve_right notOne))

private theorem multiplier_bound
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (initial : Definition51FullConfiguration d N) :
    |definition57ExactTruncatedMoleculeIndicator truncated M boundary initial| ≤ 1 := by
  have clusters := binary_product
    (fun cluster => definition53TruncatedMoleculeIndicator truncated (boundary.clusters.molecule cluster) initial)
    (fun _ => by unfold definition53TruncatedMoleculeIndicator; split <;> simp)
  have pairs := binary_product
    (fun pair => definition57ExactJoinedPairInteractionIndicator truncated M boundary initial pair)
    (fun _ => by unfold definition57ExactJoinedPairInteractionIndicator definition57PropositionIndicator
                 split <;> simp)
  have order : definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated M boundary.ambient initial) = 0 ∨
      definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated M boundary.ambient initial) = 1 := by
    unfold definition57PropositionIndicator
    split <;> simp
  rcases binary_mul (binary_mul clusters pairs) order with zero | one
  · change |(∏ cluster, _) * (∏ pair, _) * _| ≤ 1
    rw [zero]
    norm_num
  · change |(∏ cluster, _) * (∏ pair, _) * _| ≤ 1
    rw [one]
    norm_num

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

/-- On one original physical output conull set, the absolute raw created
source block of the EXISTING full truncated flow is bounded by the genuine original unsigned mixed operator
on the absolute density. All densities share this SAME output set, and
the complete existing multiplier has been bounded by its proved zero-one
values rather than replaced by a new support convention. -/
theorem ae_definition510PhysicalCreatedIndicator_originalUnsigned_bound
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indicator := definition57ExactTruncatedMoleculeIndicator truncated
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) boundary.toExactBoundary
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |∑' initial : {initial // definition56TruncatedFullFlowMap truncated tau.1 initial = output},
          indicator initial.1 * density initial.1| ≤
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => |density (chart.symm initial)|) (chart output) := by
  dsimp only
  filter_upwards [ae_definition510PhysicalCreatedFullFlow_originalUnsigned_fibers
    hd positive tau truncated target boundary] with output equality
  intro density
  rw [equality density]
  apply original_abs_mul_le
  intro initial
  exact multiplier_bound truncated _ _ _

end
end Boltzmann.HardSphere
