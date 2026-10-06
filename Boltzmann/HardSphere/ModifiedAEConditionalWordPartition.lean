module

public import Boltzmann.Molecule.MeasurableAgreeingPriorityPartition
public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.Molecule.PhysicalOpenGapPriorityBranches

/-!
# Actual modified-flow word partitions conditional on AE-measurability

Locked source: arXiv:2408.07818v3, equation (3.4), Definition 4.3 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30,
35 and 186--188. Finite actual selected histories PROVE coverage by
genuine physical words. The words' forward restricted-volume laws are
already proved. Together with an explicitly supplied AE-measurability
premise for the ACTUAL raw query map, the abstract priority construction
therefore DERIVES a measurable full-domain partition and both volume laws.

The restrictions preserve every original physical coordinate, both clocks
and the original word maps. Only the source gates change. The resulting
branches agree with the actual selected map, not merely its measurable
representative. The T corollary discharges finite history from the guarded
Alexander input but deliberately retains actual-map AE-measurability:
it does NOT derive that missing property of the unresolved D4.3 oracle.
No chronological-source converse, integral law or all-query common domain
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The actual fixed-query partition follows from proved finite-history
coverage and explicit raw-map AE-measurability, not from an assumed branch
classification or integral identity. -/
theorem exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (labels : NormalizedLineLabeling M)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (mapMeasurable : AEMeasurable (realization.flowMap query) volume) :
    ∃ (good : Set (Configuration d M.lineCount))
      (gates : ℕ → Set (Configuration d M.lineCount)),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ realization.exceptionalᶜ ∧
      (∀ index, MeasurableSet (gates index)) ∧
      let pieces := fun index =>
        (definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ)
          (definition73CollisionWordNatEnumeration M index)).restr (gates index)
      Pairwise (fun first second => Disjoint (pieces first).source (pieces second).source) ∧
      (⋃ index : ℕ, (pieces index).source) = good ∧
      ∀ index : ℕ,
        let piece := pieces index
        Measurable piece ∧ Measurable piece.symm ∧
        MeasurableSet piece.source ∧ MeasurableSet piece.target ∧
        MeasurePreserving piece (volume.restrict piece.source) (volume.restrict piece.target) ∧
        MeasurePreserving piece.symm (volume.restrict piece.target) (volume.restrict piece.source) ∧
        ∀ initial ∈ piece.source, piece initial = realization.flowMap query initial := by
  let branches (index : ℕ) :=
    definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration M index)
  have covered : ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∃ index : ℕ, initial ∈ (branches index).source ∧
        branches index initial = realization.flowMap query initial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
      with initial outside
    let certificate := realization.certificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, finiteHistory initial outside⟩
    obtain ⟨word, _length, source, value⟩ :=
      certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
        labels query regular
    obtain ⟨index, rfl⟩ := definition73CollisionWordNatEnumeration_surjective M word
    refine ⟨index, source, ?_⟩
    have reader := realization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside
    exact value.trans reader.symm
  exact exists_measurable_agreeing_priorityBranchPartition_of_aemeasurable
    volume volume (realization.flowMap query) mapMeasurable
    realization.exceptionalᶜ (by simpa only [compl_compl] using realization.exceptional_null)
    branches
    (fun index => definition73PhysicalCollisionWordBranch_measurableData
      he labels 0 (query : ℝ) (definition73CollisionWordNatEnumeration M index))
    (fun index => measurePreserving_definition73PhysicalCollisionWordBranch_restrict
      hd he labels 0 (query : ℝ) (definition73CollisionWordNatEnumeration M index))
    covered

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The actual T word partition, CONDITIONAL on the still-unproved
AE-measurability of its raw query map. The original guarded Alexander
input supplies finite history, not the measurability premise. -/
theorem exists_truncatedAE_measurable_wordPartition_of_aemeasurable
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (labels : NormalizedLineLabeling M)
    (mapMeasurable : AEMeasurable (input.truncatedAERealization.flowMap query) volume) :
    ∃ (good : Set (Configuration d M.lineCount))
      (gates : ℕ → Set (Configuration d M.lineCount)),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ input.exceptionalᶜ ∧
      (∀ index, MeasurableSet (gates index)) ∧
      let pieces := fun index =>
        (definition73PhysicalCollisionWordBranch he labels 0 (query : ℝ)
          (definition73CollisionWordNatEnumeration M index)).restr (gates index)
      Pairwise (fun first second => Disjoint (pieces first).source (pieces second).source) ∧
      (⋃ index : ℕ, (pieces index).source) = good ∧
      ∀ index : ℕ,
        let piece := pieces index
        Measurable piece ∧ Measurable piece.symm ∧
        MeasurableSet piece.source ∧ MeasurableSet piece.target ∧
        MeasurePreserving piece (volume.restrict piece.source) (volume.restrict piece.target) ∧
        MeasurePreserving piece.symm (volume.restrict piece.target) (volume.restrict piece.source) ∧
        ∀ initial ∈ piece.source, piece initial = input.truncatedAERealization.flowMap query initial := by
  exact input.truncatedAERealization.exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
    hd he query labels (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query) mapMeasurable

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
