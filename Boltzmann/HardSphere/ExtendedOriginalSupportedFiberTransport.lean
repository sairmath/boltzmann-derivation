module

public import Boltzmann.HardSphere.ExtendedOriginalAgreementAE
public import Boltzmann.Molecule.BareExtendedFiniteHistoryNullImage
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Supported E raw-fiber transport equals the original inverse pullback

Locked source: arXiv:2408.07818v3, Definition 1.1(4), equation (1.5),
Definition 3.15, equation (3.4), Proposition 4.5(2), and its COMPLETE
Appendix A proof, printed pages 3--5, 29--30, 35 and 186--188.

At a FIXED query the selected E map uses its specific IDENTITY fallback.
Its proved forward-null-image law removes the image of the null initial
E/O-disagreement set. Independently, measure preservation of the actual
original inverse excludes regular outputs whose inverse lies in that same
bad set. Both exclusions are needed: input-AE agreement alone would not
identify raw fibers.

Every remaining regular output has its literal original inverse as an E
preimage. Every other preimage in the original closed non-overlap domain
equals that point, by the proved E/O agreement and original injectivity.
All preimages outside that domain have zero weight for supported inputs.
Outside the non-overlap output domain every such weight is zero.

Thus ONE output AE set works for ALL real supported densities, without
measurability or integrability hypotheses: their actual signed and absolute
series converge, and the signed sum is the EXISTING zero-extended original
flow operator. No full-fiber singleton claim, arbitrary-fallback null-image
claim, all-output convergence, common output set for all queries, legacy
total realization, or pointwise full-D_N part-(2) package is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- On ONE output AE set at the fixed query, EVERY real input supported
in original D_N has genuinely convergent signed and absolute raw E-fiber
series, and the signed series equals the existing original O operator.
The E raw map here has IDENTITY fallback only. -/
theorem ae_extendedAE_rawFiber_supported_transport_eq_original
    {d N : ℕ} {epsilon originalBound : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound)
    (query : ℝ≥0) :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ f : Configuration d N → ℝ, SupportedInNonoverlap epsilon f →
        Summable (fun initial :
          {initial // input.extendedAERealization.flowMap query initial = output} =>
            |f initial.1|) ∧
        Summable (fun initial :
          {initial // input.extendedAERealization.flowMap query initial = output} =>
            f initial.1) ∧
        (∑' initial :
          {initial // input.extendedAERealization.flowMap query initial = output},
            f initial.1) = proposition45OriginalAmbientFlowOperator original query f output := by
  classical
  let selected := input.extendedAERealization.flowMap query
  let good : Set (Configuration d N) := {initial |
    ∀ nonoverlap : Nonoverlap epsilon initial,
      ∃ outsideOriginal : initial ∉ original.exceptional,
        selected initial = (original.flow query
          ⟨initial, ⟨nonoverlap, outsideOriginal⟩⟩ : Configuration d N)}
  have goodAE : ∀ᵐ initial : Configuration d N ∂volume, initial ∈ good := by
    filter_upwards [input.ae_allFallbacks_extendedAEFlowMap_eq_originalFlow original]
      with initial agrees
    intro nonoverlap
    obtain ⟨outsideOriginal, reader⟩ := agrees nonoverlap
    exact ⟨outsideOriginal, reader (fun _ state => state) query⟩
  have badNull : volume goodᶜ = 0 := ae_iff.mp goodAE
  have dimensionPositive : 0 < d :=
    lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) original.dimension_at_least_two
  have imageNull : volume (selected '' goodᶜ) = 0 :=
    input.volume_extendedAEFlowMap_image_eq_zero
      (M := physicalCollisionWordRawIncidence (N := N) [])
      dimensionPositive original.diameter_positive query goodᶜ badNull
  have outsideImage : ∀ᵐ output : Configuration d N ∂volume,
      output ∉ selected '' goodᶜ := measure_eq_zero_iff_ae_notMem.mp imageNull
  have goodOfPreimage {output initial : Configuration d N}
      (outside : output ∉ selected '' goodᶜ) (preimage : selected initial = output) :
      initial ∈ good := by
    by_contra bad
    exact outside ⟨initial, bad, preimage⟩
  let μ := originalRegularMeasure d N epsilon original.exceptional
  have inclusionQuasi : MeasureTheory.QuasiMeasurePreserving
      ((↑) : OriginalRegularConfiguration d N epsilon original.exceptional →
        Configuration d N) μ volume := by
    constructor
    · exact measurable_subtype_coe
    · rw [map_originalRegularMeasure_subtypeVal original.exceptional_closed]
      exact Measure.absolutelyContinuous_restrict
  have inverseGood : ∀ᵐ output :
      OriginalRegularConfiguration d N epsilon original.exceptional ∂μ,
      ((original.flow query).symm output : Configuration d N) ∈ good :=
    (original.measurePreserving_flow_symm query).quasiMeasurePreserving.ae
      (inclusionQuasi.ae goodAE)
  let claim (output : Configuration d N) : Prop :=
    ∀ f : Configuration d N → ℝ, SupportedInNonoverlap epsilon f →
      Summable (fun initial : {initial // selected initial = output} => |f initial.1|) ∧
      Summable (fun initial : {initial // selected initial = output} => f initial.1) ∧
      (∑' initial : {initial // selected initial = output}, f initial.1) =
        proposition45OriginalAmbientFlowOperator original query f output
  have onRegular : ∀ᵐ output :
      OriginalRegularConfiguration d N epsilon original.exceptional ∂μ,
      claim (output : Configuration d N) := by
    filter_upwards [inverseGood, inclusionQuasi.ae outsideImage]
      with output inverseInGood safeOutput
    let inverse := (original.flow query).symm output
    obtain ⟨outsideOriginal, agrees⟩ := inverseInGood inverse.property.1
    have inversePreimage : selected (inverse : Configuration d N) =
        (output : Configuration d N) := by
      calc
        selected (inverse : Configuration d N) =
            (original.flow query
              ⟨(inverse : Configuration d N),
                ⟨inverse.property.1, outsideOriginal⟩⟩ : Configuration d N) := agrees
        _ = (output : Configuration d N) :=
          congrArg Subtype.val ((original.flow query).apply_symm_apply output)
    let point : {initial // selected initial = (output : Configuration d N)} :=
      ⟨(inverse : Configuration d N), inversePreimage⟩
    intro f supported
    have vanishes (other : {initial // selected initial = (output : Configuration d N)})
        (different : other ≠ point) : f other.1 = 0 := by
      by_cases nonoverlap : Nonoverlap epsilon other.1
      · obtain ⟨outside, same⟩ :=
          (goodOfPreimage safeOutput other.property) nonoverlap
        let regularOther : OriginalRegularConfiguration d N epsilon original.exceptional :=
          ⟨other.1, ⟨nonoverlap, outside⟩⟩
        have forward : original.flow query regularOther = output :=
          Subtype.ext (same.symm.trans other.property)
        have equal : regularOther = inverse := by
          apply (original.flow query).injective
          exact forward.trans ((original.flow query).apply_symm_apply output).symm
        have sameInitial : other.1 = point.1 :=
          congrArg (fun state : OriginalRegularConfiguration d N epsilon original.exceptional =>
            (state : Configuration d N)) equal
        exact (different (Subtype.ext sameInitial)).elim
      · exact supported other.1 nonoverlap
    have signed : HasSum
        (fun initial : {initial // selected initial = (output : Configuration d N)} =>
          f initial.1) (f point.1) := hasSum_single point vanishes
    have absolute : HasSum
        (fun initial : {initial // selected initial = (output : Configuration d N)} =>
          |f initial.1|) |f point.1| := by
      apply hasSum_single point
      intro other different
      rw [vanishes other different, abs_zero]
    refine ⟨absolute.summable, signed.summable, signed.tsum_eq.trans ?_⟩
    change f (inverse : Configuration d N) =
      proposition45OriginalAmbientFlowOperator original query f output
    rw [proposition45OriginalAmbientFlowOperator_apply_regular]
    rfl
  have onDomain : ∀ᵐ output : Configuration d N ∂
      volume.restrict (nonoverlapSet d N epsilon), claim output := by
    rw [← map_originalRegularMeasure_subtypeVal_eq_nonoverlapSet
      original.exceptional_closed original.exceptional_null]
    exact (MeasurableEmbedding.subtype_coe
      (measurableSet_originalRegularSet original.exceptional_closed)).ae_map_iff.mpr onRegular
  have offDomain : ∀ᵐ output : Configuration d N ∂
      volume.restrict (nonoverlapSet d N epsilon)ᶜ, claim output := by
    filter_upwards [ae_restrict_of_ae outsideImage,
      ae_restrict_mem (measurableSet_nonoverlapSet d N epsilon).compl]
      with output safeOutput notNonoverlap
    intro f supported
    have vanishes (initial : {initial // selected initial = output}) : f initial.1 = 0 := by
      by_cases nonoverlap : Nonoverlap epsilon initial.1
      · obtain ⟨outside, same⟩ :=
          (goodOfPreimage safeOutput initial.property) nonoverlap
        have outputInDomain : Nonoverlap epsilon output := by
          rw [← initial.property, same]
          exact (original.flow query ⟨initial.1, ⟨nonoverlap, outside⟩⟩).property.1
        exact (notNonoverlap outputInDomain).elim
      · exact supported initial.1 nonoverlap
    have signedZero : (fun initial : {initial // selected initial = output} => f initial.1) =
        (fun _ => (0 : ℝ)) := funext vanishes
    have absoluteZero :
        (fun initial : {initial // selected initial = output} => |f initial.1|) =
        (fun _ => (0 : ℝ)) := by
      funext initial
      rw [vanishes initial, abs_zero]
    have notRegular : output ∉ originalRegularSet d N epsilon original.exceptional :=
      fun member => notNonoverlap member.1
    have operatorZero : proposition45OriginalAmbientFlowOperator original query f output = 0 :=
      Function.extend_val_apply' notRegular
    refine ⟨?_, ?_, ?_⟩
    · rw [absoluteZero]
      exact summable_zero
    · rw [signedZero]
      exact summable_zero
    · rw [signedZero, tsum_zero, operatorZero]
  exact ae_of_ae_restrict_of_ae_restrict_compl
    (nonoverlapSet d N epsilon) onDomain offDomain

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
