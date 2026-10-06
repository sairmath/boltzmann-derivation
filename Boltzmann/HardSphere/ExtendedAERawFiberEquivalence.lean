module

public import Boltzmann.HardSphere.ExtendedAEPriorityBranchPartition
public import Boltzmann.Molecule.GoodDomainBranchFiberEquivalence
public import Boltzmann.Molecule.BareExtendedFiniteHistoryNullImage

/-!
# Exact almost-everywhere raw E-fibers and their genuine branch fibers

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. A raw fiber retains every
original initial configuration, including the identity fallback on bad
inputs. Only outputs outside the PROVED forward image of a null input
complement may discard those inputs. Both equivalences below preserve
the literal original input point, with no quotient or relabeling.

The physical priority partition is constructed from the corrected
Alexander input. Its source-injective branches give countability of the
whole raw fiber almost everywhere at each fixed query. The common good
initial domain is chosen BEFORE every query; the output-null assertion
remains separately quantified for each query, not uniformly over time.

This proves neither finiteness nor real summability of the combined
fiber. Those require separate analytic arguments. In particular the
arbitrary-fallback AE equality is not used to infer a null-image law:
the raw selected map here has its specific identity fallback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Set

noncomputable section

/-- Outside the actual image of the discarded inputs, the raw fiber and
its good-domain restriction have exactly the same original points. -/
def selectedMapRawFiberEquivGoodFiber
    {α β : Type*} (selected : α → β) (good : Set α) (output : β)
    (outside : output ∉ selected '' goodᶜ) :
    {initial : α // selected initial = output} ≃
      SelectedMapGoodFiber selected good output where
  toFun initial := ⟨initial.1, by
    by_contra notGood
    exact outside ⟨initial.1, notGood, initial.property⟩, initial.property⟩
  invFun initial := ⟨initial.1, initial.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The forward restriction changes only proof fields, not the input. -/
theorem selectedMapRawFiberEquivGoodFiber_apply_val
    {α β : Type*} (selected : α → β) (good : Set α) (output : β)
    (outside : output ∉ selected '' goodᶜ)
    (initial : {initial : α // selected initial = output}) :
    (selectedMapRawFiberEquivGoodFiber selected good output outside initial).1 =
      initial.1 := rfl

/-- The inverse restriction likewise preserves the literal input. -/
theorem selectedMapRawFiberEquivGoodFiber_symm_apply_val
    {α β : Type*} (selected : α → β) (good : Set α) (output : β)
    (outside : output ∉ selected '' goodᶜ)
    (initial : SelectedMapGoodFiber selected good output) :
    ((selectedMapRawFiberEquivGoodFiber selected good output outside).symm initial).1 =
      initial.1 := rfl

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Any full-volume initial domain retains the exact raw fiber at almost
every output of a FIXED E-query, by the proved identity-fallback null
image law. No measurability assumption on that domain is needed. -/
theorem ae_extendedAE_rawFiber_equiv_goodFiber
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (good : Set (Configuration d M.lineCount))
    (goodFull : volume goodᶜ = 0) :
    ∀ᵐ output ∂volume, ∃ equiv :
      {initial // input.extendedAERealization.flowMap query initial = output} ≃
        SelectedMapGoodFiber (input.extendedAERealization.flowMap query) good output,
      (∀ initial, (equiv initial).1 = initial.1) ∧
        (∀ initial, (equiv.symm initial).1 = initial.1) := by
  have imageNull := input.volume_extendedAEFlowMap_image_eq_zero hd he query goodᶜ goodFull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  exact ⟨selectedMapRawFiberEquivGoodFiber
    (input.extendedAERealization.flowMap query) good output outside,
    fun _ => rfl, fun _ => rfl⟩

/-- ONE constructed full-volume initial domain yields, at almost every
output of EACH fixed query, an exact point-preserving equivalence of the
raw fiber with the sigma of genuine physical priority-branch fibers.
Countability follows from source injectivity, not from a collision bound. -/
theorem exists_extendedAE_rawFiber_equiv_priorityBranchFibers
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ input.exceptionalᶜ ∧
        ∀ query : ℝ≥0, ∀ᵐ output ∂volume,
          ∀ labels : NormalizedLineLabeling M, ∃ equiv :
            {initial // input.extendedAERealization.flowMap query initial = output} ≃
              Σ index : ℕ, PartialEquivSourceFiber
                (definition73PhysicalOpenGapPriorityBranch
                  he labels 0 (query : ℝ) good index) output,
            (∀ initial, (equiv initial).2.1 = initial.1) ∧
              (∀ entry, (equiv.symm entry).1 = entry.2.1) ∧
              Countable {initial // input.extendedAERealization.flowMap query initial = output} := by
  obtain ⟨good, goodMeasurable, goodFull, goodSubset, partition⟩ :=
    input.exists_extendedAE_measurable_priorityBranchPartition hd he
  refine ⟨good, goodMeasurable, goodFull, goodSubset, ?_⟩
  intro query
  filter_upwards [input.ae_extendedAE_rawFiber_equiv_goodFiber hd he query good goodFull]
    with output rawGood
  intro labels
  obtain ⟨rawEquiv, rawForward, rawInverse⟩ := rawGood
  let branches := definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good
  have data := partition query labels
  have agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = input.extendedAERealization.flowMap query initial := by
    intro index
    exact (data.2.2 index).2.2.2.2.2.2
  let branchEquiv := selectedMapGoodFiberEquivSigma
    (input.extendedAERealization.flowMap query) good branches data.1 data.2.1 agrees output
  refine ⟨rawEquiv.trans branchEquiv, ?_, ?_, ?_⟩
  · intro initial
    exact (selectedMapGoodFiberEquivSigma_apply_val
      (input.extendedAERealization.flowMap query) good branches
      data.1 data.2.1 agrees output (rawEquiv initial)).trans (rawForward initial)
  · intro entry
    exact (rawInverse (branchEquiv.symm entry)).trans
      (selectedMapGoodFiberEquivSigma_symm_apply_val
        (input.extendedAERealization.flowMap query) good branches
        data.1 data.2.1 agrees output entry)
  · letI := countable_sigmaPartialEquivSourceFiber branches output
    exact Countable.of_equiv (Σ index : ℕ, PartialEquivSourceFiber (branches index) output)
      (rawEquiv.trans branchEquiv).symm

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
