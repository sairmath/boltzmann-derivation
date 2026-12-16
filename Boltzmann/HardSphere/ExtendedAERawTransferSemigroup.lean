module

public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.HardSphere.ExtendedAEFlowSemigroup
public import Boltzmann.Molecule.RawComposedFiberEquivalence
public import Boltzmann.HardSphere.ExtendedAERawFiberTransferIntegral

/-!
# Semigroup law for the actual raw E-preimage transfer on integrable densities

Locked source: arXiv:2408.07818v3, Proposition 4.5(2), equation (3.4),
and Appendix A, printed pages 30, 35 and 186--188. The proved raw flow-map
semigroup identity is only input-AE. BOTH forward-null image laws, including
the derived law for the composed map, first give exact output-AE fiber
equivalence and summability equivalence. They do not turn an input-AE map
identity into an everywhere raw-fiber identity.

The known absolute summability of the direct raw fiber therefore transfers
to the actual composed fiber. Its explicit original-point-preserving sigma
equivalence then justifies real iterated summation, yielding the literal
two-stage raw transfer. Inner convergence is derived from full absolute
sigma convergence, not assumed for all intermediate configurations.

For integrable original densities the intermediate transfer and the nested
transfer are also integrable by the already proved actual E integral law.
This is conditional on the corrected Alexander input, does not require an
everywhere total certified realization, and makes no T-flow or full
Proposition 4.5 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Actual raw E-transfers compose almost everywhere on each integrable
original density, with exactly the original two nested preimage carriers. -/
theorem ae_extendedAE_rawFiber_transfer_semigroup
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (time start : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    ∀ᵐ output ∂volume,
      (∑' initial :
        {initial // input.extendedAERealization.flowMap (time + start) initial = output},
        f initial.1) =
      ∑' middle : {middle // input.extendedAERealization.flowMap time middle = output},
        ∑' initial : {initial // input.extendedAERealization.flowMap start initial = middle.1},
          f initial.1 := by
  let direct := input.extendedAERealization.flowMap (time + start)
  let first := input.extendedAERealization.flowMap start
  let second := input.extendedAERealization.flowMap time
  let composed := fun initial => second (first initial)
  have equal : direct =ᵐ[volume] composed := input.ae_extendedAEFlowMap_add hd he time start
  have directNull (exceptional : Set (Configuration d M.lineCount))
      (null : volume exceptional = 0) : volume (direct '' exceptional) = 0 :=
    input.volume_extendedAEFlowMap_image_eq_zero hd he (time + start) exceptional null
  have composedNull (exceptional : Set (Configuration d M.lineCount))
      (null : volume exceptional = 0) : volume (composed '' exceptional) = 0 := by
    have firstNull := input.volume_extendedAEFlowMap_image_eq_zero hd he start exceptional null
    have secondNull := input.volume_extendedAEFlowMap_image_eq_zero
      hd he time (first '' exceptional) firstNull
    simpa only [Set.image_image] using secondNull
  have sumEqual := ae_rawFiber_sum_congr_of_nullImages volume volume
    direct composed equal directNull composedNull
  have summableEqual := ae_rawFiber_summable_congr_of_nullImages volume volume
    direct composed equal directNull composedNull
  filter_upwards
    [sumEqual, summableEqual,
     (input.extendedAE_rawFiber_transfer_integrable_and_integral
       hd he (time + start) f hf).1]
    with output equality summability directAbsolute
  have composedAbsolute : Summable
      (fun initial : {initial // second (first initial) = output} => |f initial.1|) :=
    (summability (fun initial => |f initial|)).mp directAbsolute
  exact (equality f).trans
    (tsum_rawComposedFiber_eq_iterated_of_summable_abs first second output f composedAbsolute)

/-- The literal nested raw transfer in the semigroup law is genuinely
integrable: the intermediate density is first proved integrable, then
the actual E integral theorem is applied at the second time. -/
theorem integrable_extendedAE_rawFiber_transfer_composition
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (time start : ℝ≥0) (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    Integrable (fun output =>
      ∑' middle : {middle // input.extendedAERealization.flowMap time middle = output},
        ∑' initial : {initial // input.extendedAERealization.flowMap start initial = middle.1},
          f initial.1) := by
  have intermediateIntegrable :=
    (input.extendedAE_rawFiber_transfer_integrable_and_integral hd he start f hf).2.1
  exact (input.extendedAE_rawFiber_transfer_integrable_and_integral hd he time
    (fun middle =>
      ∑' initial : {initial // input.extendedAERealization.flowMap start initial = middle},
        f initial.1) intermediateIntegrable).2.1

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
