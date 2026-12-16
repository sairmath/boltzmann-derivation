module

public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.Molecule.PhysicalCollisionWordInverseIntegral

/-!
# Backward null preservation of finite modified histories without measurability

Locked source: arXiv:2408.07818v3, Definition 3.15 and the complete
Proposition 4.5 proof in Appendix A, printed pages 30 and 186--188.
Every actual finite history belongs to a genuine physical collision word.
Each such word pulls null outputs back to null inputs ON ITS SOURCE by
its actual forward restricted-volume law. Countably many words cover all
selected good inputs; identity fallback contributes only the original
null output set itself.

Thus the actual raw map preserves outer-null preimages and sends the
initial AE filter into the output AE filter without any measurability,
branch disjointization, governing-rule classification or BFK premise.
The T specialization uses only the guarded Alexander finite-history field.
This does NOT imply measurability or a Mathlib QuasiMeasurePreserving
record, which also requires an everywhere measurable map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- A genuine unrestricted physical word pulls arbitrary outer-null
outputs back to an outer-null subset of its exact source. -/
theorem volume_definition73PhysicalCollisionWordBranch_source_inter_preimage_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    let branch := definition73PhysicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    volume (branch.source ∩ branch ⁻¹' exceptional) = 0 := by
  let branch := definition73PhysicalCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalCollisionWordBranch_restrict
    hd he labels initialClock queryClock word
  have targetNull : (volume.restrict branch.target) exceptional = 0 :=
    le_antisymm ((Measure.restrict_apply_le branch.target exceptional).trans_eq hexceptional) bot_le
  have pulledNull : (volume.restrict branch.source) (branch ⁻¹' exceptional) = 0 :=
    forward.quasiMeasurePreserving.preimage_null targetNull
  simpa only [Set.inter_comm] using Measure.measure_inter_eq_zero_of_restrict pulledNull

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Finite actual selected histories give backward outer-null preservation
of the SPECIFIC identity-fallback raw map, without any measurability input. -/
theorem volume_flowMap_preimage_eq_zero_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume (realization.flowMap query ⁻¹' exceptional) = 0 := by
  classical
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let Word := List {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let branch (word : Word) :=
    definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ) word
  let pulled (word : Word) : Set (Configuration d M.lineCount) :=
    (branch word).source ∩ branch word ⁻¹' exceptional
  have pulledNull (word : Word) : volume (pulled word) = 0 :=
    volume_definition73PhysicalCollisionWordBranch_source_inter_preimage_eq_zero
      hd he labels 0 (query : ℝ) word exceptional hexceptional
  have unionNull : volume (⋃ word : Word, pulled word) = 0 := measure_iUnion_null pulledNull
  apply measure_mono_null (t := exceptional ∪ ⋃ word : Word, pulled word) ?_
    (measure_union_null hexceptional unionNull)
  intro initial member
  by_cases outside : initial ∉ realization.exceptional
  · apply Or.inr
    let certificate := realization.certificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, finiteHistory initial outside⟩
    obtain ⟨word, _length, source, value⟩ :=
      certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
        labels query regular
    have reader := realization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside
    have value' : branch word initial = realization.flowMap query initial := value.trans reader.symm
    apply Set.mem_iUnion.mpr
    refine ⟨word, source, ?_⟩
    change branch word initial ∈ exceptional
    rw [value']
    exact member
  · apply Or.inl
    have fallback : realization.flowMap query initial = initial := by
      simp only [flowMap, flowMapWithFallback, dite_eq_right outside]
    have member' : realization.flowMap query initial ∈ exceptional := member
    rw [fallback] at member'
    exact member'

/-- The actual raw map sends the AE filter into itself even before its
AE-measurability is known. This is not a measurable-map QMP record. -/
theorem tendsto_ae_flowMap_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    Filter.Tendsto (realization.flowMap query)
      (ae (volume : Measure (Configuration d M.lineCount)))
      (ae (volume : Measure (Configuration d M.lineCount))) := by
  apply Filter.tendsto_def.mpr
  intro event eventAE
  apply ae_iff.mpr
  change volume (realization.flowMap query ⁻¹' eventᶜ) = 0
  exact realization.volume_flowMap_preimage_eq_zero_of_finiteCollisions
    hd he query finiteHistory eventᶜ (ae_iff.mp eventAE)

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Actual T backward-null preservation requires no additional
measurability premise: actual word coverage and their genuine volume laws
are sufficient, with the SAME guarded finite-history input. -/
theorem volume_truncatedAEFlowMap_preimage_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0)
    (exceptional : Set (Configuration d M.lineCount)) (hexceptional : volume exceptional = 0) :
    volume (input.truncatedAERealization.flowMap query ⁻¹' exceptional) = 0 := by
  exact input.truncatedAERealization.volume_flowMap_preimage_eq_zero_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query) exceptional hexceptional

/-- Pull any output-AE physical property back through the actual T query
without first assuming or proving measurability of that map. -/
theorem tendsto_ae_truncatedAEFlowMap
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    Filter.Tendsto (input.truncatedAERealization.flowMap query)
      (ae (volume : Measure (Configuration d M.lineCount)))
      (ae (volume : Measure (Configuration d M.lineCount))) := by
  exact input.truncatedAERealization.tendsto_ae_flowMap_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
