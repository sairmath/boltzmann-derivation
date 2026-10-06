module

public import Boltzmann.Molecule.PhysicalOpenGapPriorityBranches
public import Boltzmann.HardSphere.ExtendedAECommonMeasurableGoodDomain

/-!
# Constructed volume-preserving branch partitions for the guarded E-flow

Locked source: arXiv:2408.07818v3, Remark 3.16, Definition 4.1,
equation (3.4) and Appendix A (A.1)--(A.2), printed pages 30, 35
and 186--188. On the already PROVED common measurable good domain of
the corrected Alexander input, priority-restricted genuine word branches
give a countable measurable, source-disjoint cover.

Every restricted branch and its inverse preserve the exact source/target
volumes, and the same forward branch equals the actual selected raw E-query
on its source. These properties are derived from the finite-history
rigidity and physical word laws, not supplied as a branch-partition input.
One good initial domain works for every query and every original labeling.

This produces the partition needed for subsequent fiber and integral
proofs, but does not itself reindex a raw fiber or prove summability.
Original word sources remain overlapping; only their priority restrictions
are disjoint. The exceptional-domain loss still has to be removed from
fixed-query raw fibers by the established null-image theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Actual E-flow branches on ONE measurable full-volume domain, derived
from the corrected Alexander input. Both restricted volume laws and
pointwise query agreement are part of the constructed conclusion. -/
theorem exists_extendedAE_measurable_priorityBranchPartition
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ input.exceptionalᶜ ∧
        ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
          Pairwise (fun first second => Disjoint
            (definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good first).source
            (definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good second).source) ∧
          (⋃ index : ℕ, (definition73PhysicalOpenGapPriorityBranch
            he labels 0 (query : ℝ) good index).source) = good ∧
          ∀ index : ℕ,
            let branch := definition73PhysicalOpenGapPriorityBranch
              he labels 0 (query : ℝ) good index
            Measurable branch ∧ Measurable branch.symm ∧
              MeasurableSet branch.source ∧ MeasurableSet branch.target ∧
              MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) ∧
              MeasurePreserving branch.symm (volume.restrict branch.target) (volume.restrict branch.source) ∧
              ∀ initial ∈ branch.source,
                branch initial = input.extendedAERealization.flowMap query initial := by
  obtain ⟨good, goodMeasurable, goodFull, goodSubset, goodLaw⟩ :=
    input.exists_measurable_extendedAE_commonGoodDomain hd he
  refine ⟨good, goodMeasurable, goodFull, goodSubset, ?_⟩
  intro query labels
  refine ⟨pairwise_disjoint_definition73PhysicalOpenGapPriorityBranch_source
    he labels 0 (query : ℝ) good, ?_, ?_⟩
  · apply iUnion_definition73PhysicalOpenGapPriorityBranch_source
    intro initial initialGood
    exact (goodLaw initial initialGood query labels).1
  · intro index
    have measurableData := definition73PhysicalOpenGapPriorityBranch_measurableData
      he labels 0 (query : ℝ) good goodMeasurable index
    have volumeData := measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
      hd he labels 0 (query : ℝ) good goodMeasurable index
    refine ⟨measurableData.1, measurableData.2.1, measurableData.2.2.1,
      measurableData.2.2.2, volumeData.1, volumeData.2, ?_⟩
    intro initial source
    rw [definition73PhysicalOpenGapPriorityBranch_source] at source
    have originalSource := disjointed_subset
      (fun n => (definition73PhysicalOpenGapCollisionWordBranch
        he labels 0 (query : ℝ) (definition73CollisionWordNatEnumeration M n)).source) index source.2
    exact (goodLaw initial source.1 query labels).2
      (definition73CollisionWordNatEnumeration M index) originalSource

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
