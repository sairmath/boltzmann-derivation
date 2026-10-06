module

public import Boltzmann.HardSphere.Section15CausalAEMeasurable
public import Boltzmann.HardSphere.ModifiedAEConditionalRawTransferIntegral

/-!
# Original raw-fiber density transport for the actual causal AE flow

Source: (3.4), Definition 4.3, (4.4) and Appendix A, printed pages
29--30, 35--36 and 187--188. The independently proved causal-flow
measurability discharges the generic modified-transfer theorem's missing
measurability premise. The density is summed over the LITERAL physical
output fiber of the unchanged existing raw flow, on the full original
configuration space. No molecule enumeration or arbitrary error function
is substituted for this physical sum.

AE absolute convergence, integrability, exact signed and absolute-density
integrals, and signed L1 contraction follow. Supplied AE certificates and
their finite histories remain explicit upstream dynamical inputs. This
does not assert an everywhere certified realization, pointwise convergence
for every output, old Definition-4.8 inhabitance, or the molecular (3.20)
majorant. No new partition or integral law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (realization : ModifiedDynamicsAERealization epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma))
  (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)

include hd he reading Lambda Gamma realization finiteHistory

/-- Exact physical raw-fiber density laws, with causal map measurability
proved internally rather than assumed as an input. -/
theorem section15_causal_rawFiber_transfer_integrable_and_integral
    (query : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // realization.flowMap query initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // realization.flowMap query initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // realization.flowMap query initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // realization.flowMap query initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // realization.flowMap query initial = output}, |f initial.1|) =
        ∫ initial, |f initial| :=
  realization.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => finiteHistory initial outside query)
    (realization.section15_aemeasurable_causalAEFlowMap
      hd he reading Lambda Gamma finiteHistory query) f hf

/-- The SAME physical signed transfer is L1-contractive. Absolute-density
conservation is used; no pointwise sign cancellation or error bound is assumed. -/
theorem section15_integral_abs_causal_rawFiber_transfer_le
    (query : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∫ output, |∑' initial : {initial // realization.flowMap query initial = output}, f initial.1|) ≤
      ∫ initial, |f initial| :=
  realization.integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => finiteHistory initial outside query)
    (realization.section15_aemeasurable_causalAEFlowMap
      hd he reading Lambda Gamma finiteHistory query) f hf

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization
