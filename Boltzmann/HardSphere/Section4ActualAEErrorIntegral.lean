module

public import Boltzmann.HardSphere.Section4ActualAEEquation411
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement

/-!
# Actual integrability and L1 bounds for the error in (4.12)

Both signed transport laws now refer to the SAME E and T representatives
used in the original-domain comparison. The actual error output equals
their difference almost everywhere by (4.11), hence is integrable and has
zero integral. No measurability or integrability assumption on a separately
restricted error input is introduced. All estimates keep the original
ambient configuration measure and literal raw fibers.

The two actual transports contract the signed L1 norm. Their difference
bounds the error norm by twice the input norm, the sector estimate needed
before ordered layer iteration and the grand-canonical tail argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE

open Classical MeasureTheory Set
open scoped NNReal
noncomputable section

private theorem fiberSum_abs_le {X Y : Type*} (map : X → Y)
    (finite : ∀ output, {initial | map initial = output}.Finite)
    (density : X → ℝ) (output : Y) :
    |phaseFiberSumReal map density output| ≤
      phaseFiberSumReal map (fun initial => |density initial|) output := by
  simpa only [phaseFiberSumReal, Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm
      (summable_phaseFiber_of_finite map finite (fun initial => ‖density initial‖) output)

/-- The actual E all-preimage transport contracts the signed L1 norm. -/
theorem integral_abs_actualExtended_le {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (query : ℝ≥0)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |(alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal
      query density output|) ≤ ∫ initial, |density initial| := by
  have realLaw := integrable_integral_alexanderExtendedInvariantFlowOperatorReal
    hd positive query density integrable
  have absLaw := integrable_integral_alexanderExtendedInvariantFlowOperatorReal
    hd positive query (fun initial => |density initial|) integrable.abs
  rw [← absLaw.2]
  exact integral_mono realLaw.1.abs absLaw.1
    (fiberSum_abs_le _ (finite_fiber_alexanderExtendedInvariantFlow hd positive query) density)

/-- The SAME causal particle-cap T transport contracts the signed L1 norm. -/
theorem integral_abs_actualTruncated_le {d N Lambda Gamma : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |(alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal
        query density output|) ≤ ∫ initial, |density initial| := by
  have realLaw := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma)
    hd positive capPositive query density integrable
  have absLaw := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma)
    hd positive capPositive query (fun initial => |density initial|) integrable.abs
  rw [← absLaw.2]
  exact integral_mono realLaw.1.abs absLaw.1
    (fiberSum_abs_le _ (finite_fiber_alexanderModifiedFlow hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query) density)

/-- The literal original-domain error output in (4.12) is integrable
and has zero signed mass. Only the original input needs to be integrable. -/
theorem integrable_integral_actualOriginalErrorTransport {d N Lambda Gamma : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (capPositive : 1 ≤ Lambda)
    (horizon : ℝ≥0) (timePositive : 0 < horizon) (query : ℝ≥0) (within : query ≤ horizon)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    Integrable (actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query density) ∧
      (∫ output, actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query
        density output) = 0 := by
  have extended := integrable_integral_alexanderExtendedInvariantFlowOperatorReal
    hd positive query density integrable
  have truncated := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma)
    hd positive capPositive query density integrable
  have difference : actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query density
      =ᵐ[volume] fun output =>
        (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal query density output -
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query density output := by
    filter_upwards [ae_actualOriginal_equation411 hd positive Lambda Gamma horizon timePositive query within]
      with output comparison
    exact eq_sub_iff_add_eq.mpr (by
      simpa only [ModifiedDynamicsRegularRealization.flowOperatorReal, add_comm] using
        (comparison density).symm)
  refine ⟨(extended.1.sub truncated.1).congr difference.symm, ?_⟩
  rw [integral_congr_ae difference, integral_sub extended.1 truncated.1,
    extended.2, truncated.2, sub_self]

/-- The original error output has at most twice the input L1 norm,
without replacing its physical error-domain formula by a definition. -/
theorem integral_abs_actualOriginalErrorTransport_le {d N Lambda Gamma : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (positive : 0 < epsilon) (capPositive : 1 ≤ Lambda)
    (horizon : ℝ≥0) (timePositive : 0 < horizon) (query : ℝ≥0) (within : query ≤ horizon)
    (density : Configuration d N → ℝ) (integrable : Integrable density) :
    (∫ output, |actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query
      density output|) ≤ 2 * ∫ initial, |density initial| := by
  have extended := integrable_integral_alexanderExtendedInvariantFlowOperatorReal
    hd positive query density integrable
  have truncated := section4Causal_integrable_integral_flowOperatorReal (Gamma := Gamma)
    hd positive capPositive query density integrable
  have error := (integrable_integral_actualOriginalErrorTransport (Gamma := Gamma) hd positive capPositive
    horizon timePositive query within density integrable).1
  have comparison : (∫ output, |actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query
      density output|) ≤
      (∫ output, |(alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal query density output| +
        |(alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query density output|) := by
    apply integral_mono_ae error.abs (extended.1.abs.add truncated.1.abs)
    filter_upwards [ae_actualOriginal_equation411 hd positive Lambda Gamma horizon timePositive query within]
      with output equality
    have same := equality density
    have difference : actualOriginalErrorTransport hd positive Lambda Gamma horizon timePositive query density output =
        (alexanderExtendedInvariantRegularRealization hd positive).flowOperatorReal query density output -
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowOperatorReal query density output := by
      exact eq_sub_iff_add_eq.mpr (by
        simpa only [ModifiedDynamicsRegularRealization.flowOperatorReal, add_comm] using same.symm)
    rw [difference]
    exact abs_sub _ _
  rw [integral_add extended.1.abs truncated.1.abs] at comparison
  linarith [integral_abs_actualExtended_le hd positive query density integrable,
    integral_abs_actualTruncated_le (Gamma := Gamma) hd positive capPositive query density integrable]

end
end Boltzmann.HardSphere.Section4ActualAE
