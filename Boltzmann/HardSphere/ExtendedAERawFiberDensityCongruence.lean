module

public import Boltzmann.HardSphere.ExtendedAERawFiberTransferIntegral
public import Boltzmann.Molecule.BareExtendedFiniteHistoryNullImage

/-!
# Density congruence and linearity of the literal raw E-fiber sum

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. The already proved forward-null
image law excludes the image of the ORIGINAL density-disagreement set.
At every remaining output, every actual raw preimage has equal density
values. This proves simultaneous congruence after every original-input
multiplier without assuming multiplier integrability or summability.
It asserts equality of literal sums, not their convergence.

For integrable inputs the separate raw-fiber absolute convergence theorem
justifies addition of the two signed series almost everywhere. The zero
query is exactly the identity on the original carrier, so its fiber sum
returns the original density pointwise. No total-realization operator
or PAPER multiplier is silently substituted for these exact raw sums.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- AE input density equality yields equality at EVERY original preimage
after one fixed-query output AE quantifier, by forward-null images. -/
theorem ae_extendedAE_rawFiber_density_congr
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ initial,
      input.extendedAERealization.flowMap query initial = output →
        first initial = second initial := by
  have disagreementNull : volume {initial | first initial ≠ second initial} = 0 :=
    ae_iff.mp equal
  have imageNull := input.volume_extendedAEFlowMap_image_eq_zero
    hd he query {initial | first initial ≠ second initial} disagreementNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro initial preimage
  by_contra different
  exact outside ⟨initial, different, preimage⟩

/-- ONE output AE set works for EVERY original-input multiplier.
No claim of convergence for arbitrary multipliers is made; equality
comes from actual termwise density equality on the unchanged raw fiber. -/
theorem ae_extendedAE_rawFiber_weighted_sum_congr
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ multiplier : Configuration d M.lineCount → ℝ,
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        multiplier initial.1 * first initial.1) =
      ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        multiplier initial.1 * second initial.1 := by
  filter_upwards [input.ae_extendedAE_rawFiber_density_congr
    hd he query first second equal] with output agree
  intro multiplier
  apply tsum_congr
  intro initial
  rw [agree initial.1 initial.property]

/-- Addition is justified by separately derived absolute convergence of
the two original raw-fiber series for integrable densities. -/
theorem ae_extendedAE_rawFiber_transfer_add
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (firstIntegrable : Integrable first) (secondIntegrable : Integrable second) :
    ∀ᵐ output ∂volume,
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        (first initial.1 + second initial.1)) =
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        first initial.1) +
      ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
        second initial.1 := by
  filter_upwards
    [(input.extendedAE_rawFiber_transfer_integrable_and_integral
      hd he query first firstIntegrable).1,
     (input.extendedAE_rawFiber_transfer_integrable_and_integral
      hd he query second secondIntegrable).1] with output firstSum secondSum
  have firstNorm : Summable (fun initial :
      {initial // input.extendedAERealization.flowMap query initial = output} => ‖first initial.1‖) := by
    simpa only [Real.norm_eq_abs] using firstSum
  have secondNorm : Summable (fun initial :
      {initial // input.extendedAERealization.flowMap query initial = output} => ‖second initial.1‖) := by
    simpa only [Real.norm_eq_abs] using secondSum
  exact firstNorm.of_norm.tsum_add secondNorm.of_norm

/-- The literal raw zero-query fiber has exactly its original output
point, even on exceptional inputs because the fallback is identity. -/
theorem extendedAE_rawFiber_transfer_zero
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (f : Configuration d M.lineCount → ℝ) (output : Configuration d M.lineCount) :
    (∑' initial : {initial // input.extendedAERealization.flowMap 0 initial = output},
      f initial.1) = f output := by
  let point : {initial // input.extendedAERealization.flowMap 0 initial = output} :=
    ⟨output, input.extendedAERealization.flowMap_zero output⟩
  have unique (other : {initial // input.extendedAERealization.flowMap 0 initial = output}) :
      other = point := by
    apply Subtype.ext
    exact (input.extendedAERealization.flowMap_zero other.1).symm.trans other.property
  exact (hasSum_single
    (f := fun initial : {initial // input.extendedAERealization.flowMap 0 initial = output} =>
      f initial.1) point (fun other different => (different (unique other)).elim)).tsum_eq

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
