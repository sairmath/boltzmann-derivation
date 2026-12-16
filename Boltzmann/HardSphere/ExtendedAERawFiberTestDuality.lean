module

public import Boltzmann.HardSphere.ExtendedAEBackwardNullPreservation
public import Boltzmann.HardSphere.ExtendedAERawFiberTransferIntegral

/-!
# Exact test-function duality for the raw E-fiber transfer

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. On each literal raw fiber,
evaluation of a test at the actual query state equals evaluation at the
fiber output. The explicit pointwise scalar-series identity below is the
only pullback/transfer interchange used.

The actual E-fiber integral theorem then derives integrability and the
exact signed test-function duality whenever the pulled-back weighted
input is integrable. For an integrable density and a measurable AE-bounded
test, backward-null nonsingularity pulls the bound to the original
inputs and proves that integrability. No global raw-map measurability,
everywhere boundedness, volume-preserving map or arbitrary multiplier
integrability is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open MeasureTheory

noncomputable section

/-- Exact scalar extraction on the ORIGINAL fiber, proved pointwise from
the actual output equation. It is an equality of literal real series;
it makes no separate assertion of convergence for arbitrary inputs. -/
theorem rawFiber_transfer_mul_pullback
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (query : ℝ≥0) (test density : Configuration d N → ℝ) (output : Configuration d N) :
    (∑' initial : {initial // realization.flowMap query initial = output},
      test (realization.flowMap query initial.1) * density initial.1) =
      test output * ∑' initial : {initial // realization.flowMap query initial = output},
        density initial.1 := by
  calc
    (∑' initial : {initial // realization.flowMap query initial = output},
        test (realization.flowMap query initial.1) * density initial.1) =
        ∑' initial : {initial // realization.flowMap query initial = output},
          test output * density initial.1 := by
      apply tsum_congr
      intro initial
      rw [initial.property]
    _ = test output * ∑' initial : {initial // realization.flowMap query initial = output},
        density initial.1 := tsum_mul_left

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- True integrability and exact signed duality for an integrable
pulled-back weighted input, using the original raw preimage sum. -/
theorem extendedAE_rawFiber_test_duality_of_integrable_pullback
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (test density : Configuration d M.lineCount → ℝ)
    (weightedIntegrable : Integrable
      (fun initial => test (input.extendedAERealization.flowMap query initial) * density initial)) :
    Integrable (fun output => test output *
      ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        density initial.1) ∧
      (∫ output, test output *
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density initial.1) =
        ∫ initial, test (input.extendedAERealization.flowMap query initial) * density initial := by
  have laws := input.extendedAE_rawFiber_transfer_integrable_and_integral hd he query
    (fun initial => test (input.extendedAERealization.flowMap query initial) * density initial)
    weightedIntegrable
  have reader := Filter.Eventually.of_forall
    (f := ae (volume : Measure (Configuration d M.lineCount)))
    (fun output => input.extendedAERealization.rawFiber_transfer_mul_pullback query test density output)
  exact ⟨laws.2.1.congr reader, (integral_congr_ae reader).symm.trans laws.2.2.1⟩

/-- A measurable AE-bounded test and an integrable original density
satisfy exact transfer/pullback duality. Its required weighted-input
integrability is DERIVED using the actual raw map's backward-null law. -/
theorem extendedAE_rawFiber_test_duality_of_ae_bounded
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (test density : Configuration d M.lineCount → ℝ)
    (testMeasurable : Measurable test) (densityIntegrable : Integrable density)
    (bound : ℝ) (bounded : ∀ᵐ output ∂volume, ‖test output‖ ≤ bound) :
    Integrable (fun output => test output *
      ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        density initial.1) ∧
      (∫ output, test output *
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density initial.1) =
        ∫ initial, test (input.extendedAERealization.flowMap query initial) * density initial := by
  apply input.extendedAE_rawFiber_test_duality_of_integrable_pullback hd he query test density
  exact densityIntegrable.bdd_mul
    (testMeasurable.comp_aemeasurable (input.aemeasurable_extendedAEFlowMap hd he query)).aestronglyMeasurable
    ((input.tendsto_ae_extendedAEFlowMap hd he query) bounded)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
