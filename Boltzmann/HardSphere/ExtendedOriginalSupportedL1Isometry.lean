module

public import Boltzmann.HardSphere.ExtendedOriginalSupportedFiberTransport
public import Boltzmann.HardSphere.ExtendedAERawFiberTransferIntegral

/-!
# Exact L1 isometry for original-domain supported E densities

Locked source: arXiv:2408.07818v3, Definition 1.1(4), equation (1.5),
Definition 3.15, equation (3.4), Proposition 4.5(2),(4), and its COMPLETE
Appendix A proof, printed pages 3--5, 29--30, 35 and 186--188.

The already proved supported raw-fiber comparison identifies the actual E
sum with the original inverse pullback on ONE output AE set at each fixed
query. The same set works for every real supported density and its absolute
value. The genuine original ambient operator commutes pointwise with abs,
including its zero extension. Consequently the absolute value of the signed
raw sum equals the absolute-density raw sum on that same set: supported
inputs have no merger cancellation. Both raw series are genuinely summable.

For an integrable supported input, the existing actual raw-fiber integral
theorem supplies integrability and the absolute-density integral identity.
The new AE equality upgrades its general L1 contraction to an exact L1
isometry, without a desired integral or measurability premise. The abstract
line-count API is instantiated by the explicit empty physical word, so no
extra raw incidence, dimension, or positivity hypothesis is exposed.

The E map retains its specified IDENTITY fallback. There is no assertion for
arbitrary fallbacks, all-output summability, a common output set for every
query, unsupported signed inputs, a molecule-prescribed indicator, or the
legacy total-realization Proposition-4.5 package. No original or Alexander
certificate is constructed from nothing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- The actual original inverse pullback and its ambient zero extension
commute with absolute value at every output, without an input hypothesis. -/
theorem proposition45OriginalAmbientFlowOperator_abs
    {d N : ℕ} {epsilon originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound)
    (query : ℝ≥0) (f : Configuration d N → ℝ) (output : Configuration d N) :
    proposition45OriginalAmbientFlowOperator original query (fun initial => |f initial|) output =
      |proposition45OriginalAmbientFlowOperator original query f output| := by
  classical
  by_cases regular : output ∈ originalRegularSet d N epsilon original.exceptional
  · let point : OriginalRegularConfiguration d N epsilon original.exceptional :=
      ⟨output, regular⟩
    change proposition45OriginalAmbientFlowOperator original query
        (fun initial => |f initial|) point =
      |proposition45OriginalAmbientFlowOperator original query f point|
    simp only [proposition45OriginalAmbientFlowOperator_apply_regular,
      OriginalHardSphereFlowCertificate.flowOperator_apply]
  · have leftZero : proposition45OriginalAmbientFlowOperator original query
        (fun initial => |f initial|) output = 0 := Function.extend_val_apply' regular
    have rightZero : proposition45OriginalAmbientFlowOperator original query f output = 0 :=
      Function.extend_val_apply' regular
    rw [leftZero, rightZero, abs_zero]

namespace Proposition45AlexanderAERegularityInput

variable {d N : ℕ} {epsilon originalBound : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- ONE fixed-query output AE set works for ALL real densities supported
in original D_N. Both genuine raw series converge, and taking abs of the
signed sum loses no mass on this supported class. -/
theorem ae_extendedAE_rawFiber_abs_tsum_eq_tsum_abs_of_supported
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
        |∑' initial :
          {initial // input.extendedAERealization.flowMap query initial = output},
            f initial.1| =
          ∑' initial :
            {initial // input.extendedAERealization.flowMap query initial = output},
              |f initial.1| := by
  filter_upwards [input.ae_extendedAE_rawFiber_supported_transport_eq_original original query]
    with output agreement
  intro f supported
  have absoluteSupported : SupportedInNonoverlap epsilon (fun initial => |f initial|) := by
    intro initial outside
    change |f initial| = 0
    rw [supported initial outside, abs_zero]
  have signed := agreement f supported
  have absolute := agreement (fun initial => |f initial|) absoluteSupported
  refine ⟨signed.1, signed.2.1, ?_⟩
  calc
    _ = |proposition45OriginalAmbientFlowOperator original query f output| :=
      congrArg abs signed.2.2
    _ = proposition45OriginalAmbientFlowOperator original query
        (fun initial => |f initial|) output :=
      (proposition45OriginalAmbientFlowOperator_abs original query f output).symm
    _ = _ := absolute.2.2.symm

/-- The literal signed raw E transfer of an integrable original-domain
supported density is genuinely integrable and preserves its exact L1 norm.
Neither absence of cancellation nor the desired integral identity is assumed. -/
theorem integrable_and_integral_abs_extendedAE_rawFiber_of_supported
    (input : Proposition45AlexanderAERegularityInput reading context)
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound)
    (query : ℝ≥0) (f : Configuration d N → ℝ)
    (supported : SupportedInNonoverlap epsilon f) (integrable : Integrable f) :
    Integrable (fun output =>
      ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        f initial.1) ∧
      (∫ output, |∑' initial :
        {initial // input.extendedAERealization.flowMap query initial = output}, f initial.1|) =
          ∫ initial, |f initial| := by
  have dimensionPositive : 0 < d :=
    lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) original.dimension_at_least_two
  have analytic := input.extendedAE_rawFiber_transfer_integrable_and_integral
    (M := physicalCollisionWordRawIncidence (N := N) [])
    dimensionPositive original.diameter_positive query f integrable
  refine ⟨analytic.2.1, ?_⟩
  calc
    _ = ∫ output,
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          |f initial.1| := by
      apply integral_congr_ae
      filter_upwards [input.ae_extendedAE_rawFiber_abs_tsum_eq_tsum_abs_of_supported
        original query] with output reader
      exact (reader f supported).2.2
    _ = _ := analytic.2.2.2.2

end Proposition45AlexanderAERegularityInput

end

end Boltzmann.HardSphere
