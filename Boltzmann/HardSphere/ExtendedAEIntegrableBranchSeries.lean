module

public import Boltzmann.HardSphere.ExtendedAEPriorityBranchPartition
public import Boltzmann.Molecule.PhysicalPriorityBranchTransferIntegral
public import Boltzmann.Molecule.IntegrableBranchSeries

/-!
# Actual E-priority branch series: absolute convergence and integral laws

Locked source: arXiv:2408.07818v3, Appendix A (A.1)--(A.2),
printed page 187. The actual countable physical branch partition is
constructed from the corrected Alexander input. Source disjointness and
coverage, together with the proved single-branch change of variables,
DERIVE summability of the branch norm integrals from an integrable
original density. The SAME good domain retains source coverage and actual
query agreement for subsequent exact raw-fiber reindexing; independently
chosen existential good domains are not silently identified.
Tonelli then gives almost-everywhere absolute
convergence, integrability of the actual branch series, and its exact
integral formula. None of these analytic conclusions is an input field.

The sum of the absolute branch contributions has integral equal to the
original density's absolute integral. This is NOT equality between the
absolute value of an aggregate signed sum and the sum of absolute values.
The latter distinction is essential when distinct branch targets overlap.

The source fiber of each branch retains its original physical input.
The raw selected-flow fiber has already been identified almost everywhere
by a separate exact equivalence; regrouping that raw real fiber into this
series still requires its own absolute-summability and reindexing proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Genuine constructed branch series for an integrable original density.
ONE full-volume good domain works before all queries, labels and densities.
Signed integrals are preserved, while the SUM of branch norms has exactly
the original L1 integral; no target-disjointness is presumed. -/
theorem exists_extendedAE_integrable_priorityBranchSeries
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ input.exceptionalᶜ ∧
        (∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
          (⋃ index : ℕ, (definition73PhysicalOpenGapPriorityBranch
            he labels 0 (query : ℝ) good index).source) = good ∧
          ∀ (index : ℕ) initial, initial ∈ (definition73PhysicalOpenGapPriorityBranch
            he labels 0 (query : ℝ) good index).source →
            definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good index initial =
              input.extendedAERealization.flowMap query initial) ∧
        ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M)
          (f : Configuration d M.lineCount → ℝ), Integrable f →
          let terms := fun (index : ℕ) (output : Configuration d M.lineCount) =>
            ∑' initial : PartialEquivSourceFiber
              (definition73PhysicalOpenGapPriorityBranch
                he labels 0 (query : ℝ) good index) output, f initial.1
          (∀ᵐ output ∂volume, Summable (fun index => ‖terms index output‖)) ∧
            Integrable (fun output => ∑' index, terms index output) ∧
            (∫ output, ∑' index, terms index output) = ∫ initial, f initial ∧
            Integrable (fun output => ∑' index, ‖terms index output‖) ∧
            (∫ output, ∑' index, ‖terms index output‖) = ∫ initial, ‖f initial‖ := by
  obtain ⟨good, goodMeasurable, goodFull, goodSubset, partition⟩ :=
    input.exists_extendedAE_measurable_priorityBranchPartition hd he
  refine ⟨good, goodMeasurable, goodFull, goodSubset, ?_, ?_⟩
  · intro query labels
    exact ⟨(partition query labels).2.1,
      fun index => ((partition query labels).2.2 index).2.2.2.2.2.2⟩
  intro query labels f integrable
  let branches := definition73PhysicalOpenGapPriorityBranch he labels 0 (query : ℝ) good
  let terms := fun (index : ℕ) (output : Configuration d M.lineCount) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, f initial.1
  change (∀ᵐ output ∂volume, Summable (fun index => ‖terms index output‖)) ∧
    Integrable (fun output => ∑' index, terms index output) ∧
    (∫ output, ∑' index, terms index output) = ∫ initial, f initial ∧
    Integrable (fun output => ∑' index, ‖terms index output‖) ∧
    (∫ output, ∑' index, ‖terms index output‖) = ∫ initial, ‖f initial‖
  have data := partition query labels
  have sourcesMeasurable : ∀ index, MeasurableSet (branches index).source :=
    fun index => (data.2.2 index).2.2.1
  have goodAE : ∀ᵐ initial ∂volume, initial ∈ good := ae_iff.mpr goodFull
  have fullIntegral (density : Configuration d M.lineCount → ℝ) :
      (∫ initial in ⋃ index, (branches index).source, density initial) =
        ∫ initial, density initial := by
    rw [data.2.1, Measure.restrict_eq_self_of_ae_mem goodAE]
  have termIntegrable : ∀ index, Integrable (terms index) := by
    intro index
    exact (integrable_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber_iff
      hd he labels 0 (query : ℝ) good goodMeasurable index f).mpr integrable.integrableOn
  have termIntegral (index : ℕ) :
      (∫ output, terms index output) = ∫ initial in (branches index).source, f initial :=
    integral_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
      hd he labels 0 (query : ℝ) good goodMeasurable index f
  have normIntegral (index : ℕ) :
      (∫ output, ‖terms index output‖) =
        ∫ initial in (branches index).source, ‖f initial‖ := by
    simpa only [Real.norm_eq_abs] using
      (integrable_and_integral_abs_tsum_definition73PhysicalOpenGapPriorityBranch_sourceFiber
        hd he labels 0 (query : ℝ) good goodMeasurable index f integrable.integrableOn).2
  have sourceSum := hasSum_integral_iUnion sourcesMeasurable data.1 integrable.integrableOn
  have normSourceSum := hasSum_integral_iUnion sourcesMeasurable data.1
    integrable.norm.integrableOn
  have normIntegralSummable : Summable (fun index => ∫ output, ‖terms index output‖) :=
    normSourceSum.summable.congr (fun index => (normIntegral index).symm)
  have signed := ae_summable_norm_and_integrable_tsum_of_integral_norm
    volume terms termIntegrable normIntegralSummable
  have norms := ae_summable_norm_and_integrable_tsum_of_integral_norm
    volume (fun index output => ‖terms index output‖) (fun index => (termIntegrable index).norm)
    (by simpa only [norm_norm] using normIntegralSummable)
  refine ⟨signed.1, signed.2.1, ?_, norms.2.1, ?_⟩
  · calc
      (∫ output, ∑' index, terms index output) =
          ∑' index, ∫ output, terms index output := signed.2.2
      _ = ∑' index, ∫ initial in (branches index).source, f initial :=
        tsum_congr termIntegral
      _ = ∫ initial in ⋃ index, (branches index).source, f initial := sourceSum.tsum_eq
      _ = ∫ initial, f initial := fullIntegral f
  · calc
      (∫ output, ∑' index, ‖terms index output‖) =
          ∑' index, ∫ output, ‖terms index output‖ := norms.2.2
      _ = ∑' index, ∫ initial in (branches index).source, ‖f initial‖ :=
        tsum_congr normIntegral
      _ = ∫ initial in ⋃ index, (branches index).source, ‖f initial‖ := normSourceSum.tsum_eq
      _ = ∫ initial, ‖f initial‖ := fullIntegral (fun initial => ‖f initial‖)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
