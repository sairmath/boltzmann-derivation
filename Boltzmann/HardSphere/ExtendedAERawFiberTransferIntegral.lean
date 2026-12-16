module

public import Boltzmann.HardSphere.ExtendedAERawFiberEquivalence
public import Boltzmann.HardSphere.ExtendedAEIntegrableBranchSeries
public import Boltzmann.Molecule.SigmaBranchFiberSummability

/-!
# Integrable raw E-flow preimage sums on the original carrier

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. The corrected Alexander input
supplies certificates only outside its null exceptional set; the raw
selected E-map uses the specified identity fallback on that set.

For an integrable real density, this module proves almost-everywhere
absolute summability on the FULL raw preimage subtype, integrability of
its actual signed and absolute-density sums, and both exact integral
formulas. A SINGLE constructed good domain retains both the analytic
branch bounds and the physical branch-to-query agreement. The proven
null forward image removes bad inputs at each fixed output query.
Exact point-preserving equivalences then reindex the raw fiber; no
quotient, alternate density, or independently chosen good domain is used.

The absolute-density sum is distinct from the absolute value of the
signed sum. The latter gives an L1 contraction, not generally an L1
isometry when distinct branches merge. No all-output summability, finite
fiber bound, T-flow law, semigroup, or complete Proposition 4.5 is claimed.
The legacy total-realization transport is not silently identified with
this guarded-realization raw preimage sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The literal full raw E-query fiber has an absolutely summable density
almost everywhere for every integrable original density. Its signed and
absolute-density sums are integrable and preserve the corresponding
original integrals, using the SAME proved physical partition. -/
theorem extendedAE_rawFiber_transfer_integrable_and_integral
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // input.extendedAERealization.flowMap query initial = output} =>
        |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          f initial.1) ∧
      (∫ output,
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          f initial.1) = ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          |f initial.1|) ∧
      (∫ output,
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          |f initial.1|) = ∫ initial, |f initial| := by
  obtain ⟨good, _goodMeasurable, goodFull, _goodSubset, partition, analytic⟩ :=
    input.exists_extendedAE_integrable_priorityBranchSeries hd he
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let branches := definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good
  let terms := fun (index : ℕ) (output : Configuration d M.lineCount) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, f initial.1
  let absoluteTerms := fun (index : ℕ) (output : Configuration d M.lineCount) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, |f initial.1|
  have laws := analytic query labels f hf
  have normReader (index : ℕ) (output : Configuration d M.lineCount) :
      ‖terms index output‖ = absoluteTerms index output := by
    simpa only [Real.norm_eq_abs] using
      abs_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
        he labels 0 (query : ℝ) good index f output
  have fiberLaws : ∀ᵐ output ∂volume,
      Summable (fun initial :
        {initial // input.extendedAERealization.flowMap query initial = output} => |f initial.1|) ∧
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        f initial.1) = ∑' index, terms index output ∧
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        |f initial.1|) = ∑' index, ‖terms index output‖ := by
    filter_upwards [input.ae_extendedAE_rawFiber_equiv_goodFiber hd he query good goodFull,
      laws.1] with output rawGood normSummable
    obtain ⟨rawEquiv, rawReader, _rawInverseReader⟩ := rawGood
    have sourceDisjoint := pairwise_disjoint_definition73PhysicalOpenGapPriorityBranch_source
      he labels 0 (query : ℝ) good
    have data := partition query labels
    let branchEquiv := selectedMapGoodFiberEquivSigma
      (input.extendedAERealization.flowMap query) good branches sourceDisjoint data.1 data.2 output
    let equiv := rawEquiv.trans branchEquiv
    have reader : ∀ initial, (equiv initial).2.1 = initial.1 := by
      intro initial
      exact (selectedMapGoodFiberEquivSigma_apply_val
        (input.extendedAERealization.flowMap query) good branches
        sourceDisjoint data.1 data.2 output (rawEquiv initial)).trans (rawReader initial)
    have absoluteSummable : Summable (fun index => absoluteTerms index output) :=
      normSummable.congr (fun index => normReader index output)
    refine ⟨summable_abs_of_equivSigmaPartialEquivSourceFiber
      branches f output equiv Subtype.val reader absoluteSummable,
      tsum_of_equivSigmaPartialEquivSourceFiber_eq_iterated
        branches f output equiv Subtype.val reader absoluteSummable, ?_⟩
    calc
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          |f initial.1|) = ∑' index, absoluteTerms index output :=
        tsum_of_equivSigmaPartialEquivSourceFiber_eq_iterated
          branches (fun initial => |f initial|) output equiv Subtype.val reader
          (by simpa only [abs_abs] using absoluteSummable)
      _ = ∑' index, ‖terms index output‖ :=
        tsum_congr (fun index => (normReader index output).symm)
  have signedEq := fiberLaws.mono (fun _ law => law.2.1)
  have absoluteEq := fiberLaws.mono (fun _ law => law.2.2)
  refine ⟨fiberLaws.mono (fun _ law => law.1),
    laws.2.1.congr (Filter.EventuallyEq.symm signedEq),
    (integral_congr_ae signedEq).trans laws.2.2.1,
    laws.2.2.2.1.congr (Filter.EventuallyEq.symm absoluteEq), ?_⟩
  exact (integral_congr_ae absoluteEq).trans
    (by simpa only [Real.norm_eq_abs] using laws.2.2.2.2)

/-- The actual raw signed preimage transfer is L1-contractive. The proof
uses the triangle inequality for an absolutely summable RAW fiber, never
termwise facts inferred from an aggregate signed identity. -/
theorem integral_abs_extendedAE_rawFiber_transfer_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∫ output, |∑' initial :
      {initial // input.extendedAERealization.flowMap query initial = output}, f initial.1|) ≤
        ∫ initial, |f initial| := by
  have laws := input.extendedAE_rawFiber_transfer_integrable_and_integral hd he query f hf
  rw [← laws.2.2.2.2]
  apply integral_mono_ae laws.2.1.abs laws.2.2.2.1
  filter_upwards [laws.1] with output summable
  have normSummable : Summable (fun initial :
      {initial // input.extendedAERealization.flowMap query initial = output} => ‖f initial.1‖) := by
    simpa only [Real.norm_eq_abs] using summable
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm normSummable

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
