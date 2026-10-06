module

public import Boltzmann.Molecule.PhysicalOpenGapPriorityBranches
public import Boltzmann.Molecule.PartialEquivSourceFiberTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Integral formulas for one actual physical priority branch

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the single-branch inverse change of variables in (A.1)--(A.2).
The branch is the SAME physical open-gap word restricted to its genuine
measurable priority source inside the supplied good domain. Both of its
restricted-volume laws have already been proved from actual collision
geometry and the original physical coordinate charts.

The formulas below retain that exact source, target, inverse, and literal
original-input source fiber. They derive inverse integrability, integral
identities, and a true single-branch L1 identity for source-integrable real
inputs. The unconditional real integral formulas use the usual Bochner
zero convention outside integrability; they alone do not assert L1 bounds.

There is no assertion that different targets are disjoint, that countably
many branch contributions are summable, or that a selected-flow fiber or
full transport operator has an integral law. Original complementary
coordinates and both physical clocks are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Nonnegative change of variables for the actual inverse priority branch
on the exact original target/source restricted volumes. -/
theorem lintegral_definition73PhysicalOpenGapPriorityBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ output in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).target,
      f ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).symm output)) =
      ∫⁻ initial in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source, f initial :=
  (measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
    hd he labels initialClock queryClock good goodMeasurable index).2.lintegral_comp hf

/-- Inverse-pulled real integrability on the genuine target is exactly
real integrability on the genuine source, with no extra input measurability. -/
theorem integrableOn_definition73PhysicalOpenGapPriorityBranch_symm_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    IntegrableOn (fun output => f ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).symm output))
        (definition73PhysicalOpenGapPriorityBranch
          he labels initialClock queryClock good index).target ↔
      IntegrableOn f (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source := by
  let branch := definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index
  have laws := measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
    hd he labels initialClock queryClock good goodMeasurable index
  have data := definition73PhysicalOpenGapPriorityBranch_measurableData
    he labels initialClock queryClock good goodMeasurable index
  change Integrable (f ∘ branch.symm) (volume.restrict branch.target) ↔
    Integrable f (volume.restrict branch.source)
  constructor
  · intro pulled
    have twice := laws.1.integrable_comp_of_integrable pulled
    apply twice.congr
    filter_upwards [ae_restrict_mem data.2.2.1] with initial member
    exact congrArg f (branch.left_inv member)
  · intro original
    exact laws.2.integrable_comp_of_integrable original

/-- Exact inverse real integral, including the standard nonintegrable-zero
convention; the preceding theorem separately controls integrability. -/
theorem integral_definition73PhysicalOpenGapPriorityBranch_symm
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    (∫ output in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).target,
      f ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).symm output)) =
      ∫ initial in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source, f initial := by
  let branch := definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index
  have inverse := (measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
    hd he labels initialClock queryClock good goodMeasurable index).2
  by_cases integrable : IntegrableOn f branch.source
  · have measurable : AEStronglyMeasurable f
        ((volume.restrict branch.target).map branch.symm) := by
      rw [inverse.map_eq]
      exact integrable.aestronglyMeasurable
    have formula := integral_map inverse.measurable.aemeasurable measurable
    rw [inverse.map_eq] at formula
    exact formula.symm
  · have inverseNotIntegrable : ¬ IntegrableOn
        (fun output => f (branch.symm output)) branch.target := by
      intro pulled
      exact integrable ((integrableOn_definition73PhysicalOpenGapPriorityBranch_symm_iff
        hd he labels initialClock queryClock good goodMeasurable index f).mp pulled)
    rw [integral_undef inverseNotIntegrable, integral_undef integrable]

/-- Integrability of the genuine inverse target-indicator, without any
assumption about overlap of different branch targets. -/
theorem integrable_definition73PhysicalOpenGapPriorityBranch_inverseIndicator_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    Integrable ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).target.indicator
      (fun output => f ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).symm output))) ↔
      IntegrableOn f (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source := by
  rw [integrable_indicator_iff
    (definition73PhysicalOpenGapPriorityBranch_measurableData
      he labels initialClock queryClock good goodMeasurable index).2.2.2]
  exact integrableOn_definition73PhysicalOpenGapPriorityBranch_symm_iff
    hd he labels initialClock queryClock good goodMeasurable index f

/-- The full-volume integral of this exact target-indicator equals the
source-restricted integral of the unchanged physical density. -/
theorem integral_definition73PhysicalOpenGapPriorityBranch_inverseIndicator
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    (∫ output, (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).target.indicator
      (fun final => f ((definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).symm final)) output) =
      ∫ initial in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source, f initial := by
  rw [integral_indicator
    (definition73PhysicalOpenGapPriorityBranch_measurableData
      he labels initialClock queryClock good goodMeasurable index).2.2.2]
  exact integral_definition73PhysicalOpenGapPriorityBranch_symm
    hd he labels initialClock queryClock good goodMeasurable index f

/-- The literal original-input source-fiber transfer is measurable for a
measurable density, by the proved inverse-indicator formula. -/
theorem measurable_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) (hf : Measurable f) :
    Measurable (fun output => ∑' initial : PartialEquivSourceFiber
      (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, f initial.1) := by
  simp_rw [tsum_partialEquivSourceFiber_eq_inverseIndicator]
  have data := definition73PhysicalOpenGapPriorityBranch_measurableData
    he labels initialClock queryClock good goodMeasurable index
  exact (hf.comp data.2.1).indicator data.2.2.2

/-- Integrability of the actual source-fiber sum is exactly source
integrability, not a premise about a selected full flow fiber. -/
theorem integrable_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber_iff
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    Integrable (fun output => ∑' initial : PartialEquivSourceFiber
      (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, f initial.1) ↔
      IntegrableOn f (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source := by
  simp_rw [tsum_partialEquivSourceFiber_eq_inverseIndicator]
  exact integrable_definition73PhysicalOpenGapPriorityBranch_inverseIndicator_iff
    hd he labels initialClock queryClock good goodMeasurable index f

/-- Exact integral of the literal source-fiber series for one priority
branch, with all original physical coordinates preserved. -/
theorem integral_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ) :
    (∫ output, ∑' initial : PartialEquivSourceFiber
      (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, f initial.1) =
      ∫ initial in (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source, f initial := by
  simp_rw [tsum_partialEquivSourceFiber_eq_inverseIndicator]
  exact integral_definition73PhysicalOpenGapPriorityBranch_inverseIndicator
    hd he labels initialClock queryClock good goodMeasurable index f

/-- Absolute value commutes with this SINGLE source-fiber sum because
that fiber has at most one original input. No aggregate analogue is claimed. -/
theorem abs_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (index : ℕ)
    (f : Configuration d M.lineCount → ℝ) (output : Configuration d M.lineCount) :
    |∑' initial : PartialEquivSourceFiber (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, f initial.1| =
      ∑' initial : PartialEquivSourceFiber (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, |f initial.1| := by
  let branch := definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index
  rw [tsum_partialEquivSourceFiber_eq_inverseIndicator branch f output,
    tsum_partialEquivSourceFiber_eq_inverseIndicator branch (fun initial => |f initial|) output]
  by_cases member : output ∈ branch.target
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, abs_zero]

/-- Source-integrable real input gives an integrable exact branch transfer
and equality of its true L1 integral with the source absolute integral. -/
theorem integrable_and_integral_abs_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) (f : Configuration d M.lineCount → ℝ)
    (hf : IntegrableOn f (definition73PhysicalOpenGapPriorityBranch
      he labels initialClock queryClock good index).source) :
    Integrable (fun output => ∑' initial : PartialEquivSourceFiber
      (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index) output, f initial.1) ∧
      (∫ output, |∑' initial : PartialEquivSourceFiber
        (definition73PhysicalOpenGapPriorityBranch
          he labels initialClock queryClock good index) output, f initial.1|) =
        ∫ initial in (definition73PhysicalOpenGapPriorityBranch
          he labels initialClock queryClock good index).source, |f initial| := by
  refine ⟨(integrable_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber_iff
    hd he labels initialClock queryClock good goodMeasurable index f).mpr hf, ?_⟩
  simp_rw [abs_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber]
  exact integral_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
    hd he labels initialClock queryClock good goodMeasurable index (fun initial => |f initial|)

end

end Boltzmann.Molecule
