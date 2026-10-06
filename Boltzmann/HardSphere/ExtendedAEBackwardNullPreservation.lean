module

public import Boltzmann.HardSphere.ExtendedAEPriorityBranchPartition
public import Boltzmann.Molecule.BareExtendedMeasurableQueryExtension

/-!
# Backward-null nonsingularity of the actual raw E-query

Locked source: arXiv:2408.07818v3, Proposition 4.5 and its complete
Appendix A proof, printed pages 35 and 186--188. The constructed physical
source partition and its forward restricted-volume laws imply that the
raw selected E-map pulls every outer-null output set back to an outer-null
input set. This direction is proved separately from the earlier
forward-null image theorem; neither direction is inferred from the other.

The raw map is only known AEMeasurable. Accordingly the conclusions are
null-preimage preservation, absolute continuity of its pushforward and
the actual AE-filter mapping law, NOT a Mathlib QuasiMeasurePreserving
record, which additionally requires everywhere measurability. The AE law
allows a query state to satisfy the original Alexander good-state
properties at a fixed restart query. No semigroup or shifted certificate
is silently assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set Filter
open scoped NNReal

noncomputable section

/-- The actual raw selected E-query pulls arbitrary outer-null output
sets back to outer-null input sets, by its constructed source partition. -/
theorem volume_extendedAEFlowMap_preimage_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume (input.extendedAERealization.flowMap query ⁻¹' exceptional) = 0 := by
  obtain ⟨good, goodMeasurable, goodFull, _goodSubset, partition⟩ :=
    input.exists_extendedAE_measurable_priorityBranchPartition hd he
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let branches := definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good
  have data := partition query labels
  have branchNull (index : ℕ) :
      volume ((branches index ⁻¹' exceptional) ∩ (branches index).source) = 0 := by
    have targetNull : (volume.restrict (branches index).target) exceptional = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hexceptional) bot_le
    have forward := (measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
      hd he labels 0 (query : ℝ) good goodMeasurable index).1
    exact Measure.measure_inter_eq_zero_of_restrict
      (forward.quasiMeasurePreserving.preimage_null targetNull)
  apply measure_mono_null (t := goodᶜ ∪
    ⋃ index, ((branches index ⁻¹' exceptional) ∩ (branches index).source)) ?_
    (measure_union_null goodFull (measure_iUnion_null branchNull))
  intro initial reached
  by_cases initialGood : initial ∈ good
  · apply Or.inr
    have inUnion : initial ∈ ⋃ index, (branches index).source := by
      rw [data.2.1]
      exact initialGood
    obtain ⟨index, source⟩ := mem_iUnion.mp inUnion
    apply mem_iUnion.mpr
    refine ⟨index, ?_, source⟩
    change branches index initial ∈ exceptional
    rw [(data.2.2 index).2.2.2.2.2.2 initial source]
    exact reached
  · exact Or.inl initialGood

/-- The pushforward of volume by the AEMeasurable raw E-query is
absolutely continuous with respect to volume; no raw global
measurability or volume-preservation equality is asserted. -/
theorem absolutelyContinuous_map_extendedAEFlowMap
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    volume.map (input.extendedAERealization.flowMap query) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro exceptional measurableExceptional nullExceptional
  rw [Measure.map_apply_of_aemeasurable
    (input.aemeasurable_extendedAEFlowMap hd he query) measurableExceptional]
  exact input.volume_extendedAEFlowMap_preimage_eq_zero
    hd he query exceptional nullExceptional

/-- Every volume-AE state property pulls back along a fixed actual raw
E-query. This is weaker than an everywhere-measurable QMP record and is
the exact restart-state fact needed by a later semigroup proof. -/
theorem tendsto_ae_extendedAEFlowMap
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    Tendsto (input.extendedAERealization.flowMap query) (ae volume) (ae volume) :=
  (Measure.tendsto_ae_map (input.aemeasurable_extendedAEFlowMap hd he query)).mono_right
    (input.absolutelyContinuous_map_extendedAEFlowMap hd he query).ae_le

/-- At a fixed restart query, almost every raw E-state lies outside the
ORIGINAL Alexander exceptional set and so has its guarded certificate. -/
theorem ae_extendedAEFlowMap_not_mem_exceptional
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    ∀ᵐ initial ∂volume, input.extendedAERealization.flowMap query initial ∉ input.exceptional :=
  (input.tendsto_ae_extendedAEFlowMap hd he query)
    (measure_eq_zero_iff_ae_notMem.mp input.exceptional_null)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
