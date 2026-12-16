module

public import Boltzmann.Molecule.Section15CausalWordRigidityAE
public import Boltzmann.HardSphere.Section15CausalPhysicalCoverage

/-!
# One common measurable initial domain for the actual causal AE flow

Source: Definitions 3.15 and 4.3 and Appendix A. Intersect the supplied
AE realization's good initial set with the PROVED uniform causal word
rigidity set, then remove the measurable hull of the single null failure
set. On its complement every query and original labeling has genuine
word coverage, and every admitted causal word returns the same original
selected trajectory value, for EVERY raw fallback.

There is no uncountable union of exceptional query sets, measurable-flow
premise, old Definition-4.3 oracle or new dynamics existence assertion.
AE certificate existence and finite histories remain the explicit upstream
inputs; exceptional initial states are not given physical certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization
noncomputable section
open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

/-- One measurable full-volume initial domain precedes ALL query, word,
label and fallback choices. Its actual coverage and rigidity are derived. -/
theorem section15_exists_measurable_causalAE_commonGoodDomain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (realization : ModifiedDynamicsAERealization epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma))
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ realization.exceptionalᶜ ∧
        ∀ initial ∈ good, ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
          (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
              labels 0 (query : ℝ) word []).source) ∧
          ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
              labels 0 (query : ℝ) word []).source →
            ∀ fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount,
              section15CausalPhysicalWordBranch he reading Lambda Gamma labels
                0 (query : ℝ) word [] initial = realization.flowMapWithFallback fallback query initial := by
  let law (initial : Configuration d M.lineCount) : Prop :=
    ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
      (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
          labels 0 (query : ℝ) word []).source) ∧
      ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
          labels 0 (query : ℝ) word []).source →
        ∀ fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount,
          section15CausalPhysicalWordBranch he reading Lambda Gamma labels
            0 (query : ℝ) word [] initial = realization.flowMapWithFallback fallback query initial
  have goodAE : ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      initial ∉ realization.exceptional ∧ law initial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null,
      section15_ae_causal_allFiniteQueries_word_length_and_output (M := M) hd he,
      realization.section15_ae_allQueries_allFallbacks_causal_physical_source_output
        he reading Lambda Gamma finiteHistory] with initial outside rigid covered
    refine ⟨outside, ?_⟩
    intro query labels
    obtain ⟨actualWord, _, actualSource, _⟩ := covered query labels (fun _ state => state)
    refine ⟨⟨actualWord, actualSource⟩, ?_⟩
    intro word source fallback
    let certificate := realization.certificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, finiteHistory initial outside query⟩
    have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
        (fun line => initial (labels line)) := by
      funext line
      change Kinetic.freeTransport (-0) (initial (labels line)) = _
      rw [neg_zero, Kinetic.freeTransport_zero]
    have gate : section15CausalWordGate he reading Lambda Gamma word []
        0 (query : ℝ) (fun line => initial (labels line)) := by
      rw [section15CausalPhysicalWordBranch_source] at source
      change section15CausalWordGate he reading Lambda Gamma word [] 0 (query : ℝ)
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
      rwa [chart] at source
    have output := (rigid reading Lambda Gamma certificate query regular labels word gate).2
    rw [realization.flowMapWithFallback_apply_of_not_mem fallback query initial outside]
    change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch he word
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) = certificate.trajectory query
    rw [chart, output, MeasurableEquiv.symm_apply_apply]
  let bad : Set (Configuration d M.lineCount) :=
    {initial | ¬ (initial ∉ realization.exceptional ∧ law initial)}
  have badNull : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    simpa only [bad, Set.mem_ofPred_eq, not_not] using goodAE
  let good : Set (Configuration d M.lineCount) := (toMeasurable volume bad)ᶜ
  have property : ∀ initial ∈ good, initial ∉ realization.exceptional ∧ law initial := by
    intro initial inside
    by_contra failed
    exact inside (subset_toMeasurable volume bad failed)
  refine ⟨good, (measurableSet_toMeasurable volume bad).compl, ?_,
    fun initial inside => (property initial inside).1,
    fun initial inside => (property initial inside).2⟩
  change volume ((toMeasurable volume bad)ᶜ)ᶜ = 0
  rw [compl_compl, measure_toMeasurable, badNull]

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
