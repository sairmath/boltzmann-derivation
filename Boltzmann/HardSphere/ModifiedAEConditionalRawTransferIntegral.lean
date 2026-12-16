module

public import Boltzmann.HardSphere.ModifiedAEConditionalWordPartition
public import Boltzmann.Molecule.RawFiberPartitionTransferIntegral
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Actual modified raw transfer integrals conditional on AE-measurability

Locked source: arXiv:2408.07818v3, equation (3.4), Definition 4.3 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30,
35 and 186--188. For a guarded selection with finite histories through
the fixed query, actual collision words and explicit raw-map
AE-measurability CONSTRUCT a genuine full-domain branch partition.
The actual identity-fallback null-image theorem removes precisely its
discarded initial complement from raw output fibers. The generic exact
fiber argument then derives convergence, true integrability and (4.4).

For T the original guarded Alexander input supplies finite history.
AE-measurability of the ACTUAL T map remains an explicit unresolved
hypothesis in every T theorem name and statement. No partition or integral
identity is assumed; neither is the missing measurability silently proved
from the semantically unresolved Definition-4.3 oracle. Both size readings
remain explicit. The signed raw transfer is L1-contractive, not asserted
isometric; the absolute-density transfer has the exact absolute integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Actual raw-fiber convergence and integral preservation from finite
selected histories and explicit AE-measurability. The physical partition
and discarded-set null image are DERIVED, not supplied as assumptions. -/
theorem rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (mapMeasurable : AEMeasurable (realization.flowMap query) volume)
    (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // realization.flowMap query initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // realization.flowMap query initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // realization.flowMap query initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // realization.flowMap query initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // realization.flowMap query initial = output}, |f initial.1|) =
        ∫ initial, |f initial| := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  obtain ⟨good, gates, _goodMeasurable, goodFull, _goodSubset, _gatesMeasurable,
      disjoint, union, properties⟩ :=
    realization.exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
      hd he query labels finiteHistory mapMeasurable
  let branches := fun index =>
    (definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration M index)).restr (gates index)
  apply rawFiber_transfer_integrable_and_integral_of_full_branchPartition
    volume volume (realization.flowMap query) good goodFull branches
    (fun index => ⟨(properties index).1, (properties index).2.1,
      (properties index).2.2.1, (properties index).2.2.2.1⟩)
    (fun index => (properties index).2.2.2.2.1)
    (fun index => (properties index).2.2.2.2.2.1)
    disjoint union (fun index => (properties index).2.2.2.2.2.2)
    (realization.volume_flowMap_image_eq_zero_of_finiteCollisions
      hd he query finiteHistory goodᶜ goodFull) f hf

/-- Signed L1 contraction follows from the actually absolutely summable
RAW fiber and its absolute-density integral, not signed cancellations. -/
theorem integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (mapMeasurable : AEMeasurable (realization.flowMap query) volume)
    (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∫ output, |∑' initial : {initial // realization.flowMap query initial = output}, f initial.1|) ≤
      ∫ initial, |f initial| := by
  have laws := realization.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query finiteHistory mapMeasurable f hf
  rw [← laws.2.2.2.2]
  apply integral_mono_ae laws.2.1.abs laws.2.2.2.1
  filter_upwards [laws.1] with output summable
  have normSummable : Summable (fun initial :
      {initial // realization.flowMap query initial = output} => ‖f initial.1‖) := by
    simpa only [Real.norm_eq_abs] using summable
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm normSummable

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- The actual T version of (4.4), still CONDITIONAL on AE-measurability
of its literal identity-fallback query map. Alexander supplies only the
finite selected histories here; no oracle measurability is asserted. -/
theorem truncatedAE_rawFiber_transfer_integrable_and_integral_of_aemeasurable
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0)
    (mapMeasurable : AEMeasurable (input.truncatedAERealization.flowMap query) volume)
    (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // input.truncatedAERealization.flowMap query initial = output} =>
        |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // input.truncatedAERealization.flowMap query initial = output},
          f initial.1) ∧
      (∫ output,
        ∑' initial : {initial // input.truncatedAERealization.flowMap query initial = output},
          f initial.1) = ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // input.truncatedAERealization.flowMap query initial = output},
          |f initial.1|) ∧
      (∫ output,
        ∑' initial : {initial // input.truncatedAERealization.flowMap query initial = output},
          |f initial.1|) = ∫ initial, |f initial| := by
  exact input.truncatedAERealization.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query) mapMeasurable f hf

/-- Conditional signed T-transfer L1 contraction. This retains the same
explicit actual-map AE-measurability premise as the integral theorem. -/
theorem integral_abs_truncatedAE_rawFiber_transfer_le_of_aemeasurable
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0)
    (mapMeasurable : AEMeasurable (input.truncatedAERealization.flowMap query) volume)
    (f : Configuration d M.lineCount → ℝ) (hf : Integrable f) :
    (∫ output, |∑' initial :
      {initial // input.truncatedAERealization.flowMap query initial = output}, f initial.1|) ≤
        ∫ initial, |f initial| := by
  exact input.truncatedAERealization.integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query) mapMeasurable f hf

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
