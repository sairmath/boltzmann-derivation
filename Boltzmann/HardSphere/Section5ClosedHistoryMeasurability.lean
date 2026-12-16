module

public import Boltzmann.HardSphere.Section5PrescribedReplayMeasurable
public import Mathlib.Topology.Order.IsLUB

/-!
# Measurable agreement of actual closed histories

An admissible history is determined by its initial state and its values
on a countable dense set before the closed horizon. Position continuity
and left continuity of velocity retain the terminal incoming state.
Consequently fixed-query AE measurability gives a null-measurable CLOSED
history-agreement event. No outgoing germ or pointwise measurable choice
of a complete trajectory is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

/-- Initial state and dense incoming queries determine the complete closed
history, including the incoming velocity at the terminal query. -/
theorem trajectoryPrefixEquivalent_iff_dense_queries
    {d N : ℕ} {epsilon : ℝ} {first second : RawTrajectory d N}
    (firstAdmissible : AdmissibleTrajectory epsilon first)
    (secondAdmissible : AdmissibleTrajectory epsilon second)
    (queries : Set ℝ≥0) (dense : Dense queries) (horizon : ℝ≥0) :
    TrajectoryPrefixEquivalent horizon first second ↔
      first 0 = second 0 ∧ ∀ query ∈ queries, query ≤ horizon → first query = second query := by
  constructor
  · intro same
    exact ⟨trajectoryPrefixEquivalent_iff.mp same 0 zero_le,
      fun query _ bounded => trajectoryPrefixEquivalent_iff.mp same query bounded⟩
  · rintro ⟨initialized, tested⟩
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    by_cases zero : query = 0
    · simpa only [zero] using initialized
    · have positive : 0 < query := lt_of_le_of_ne zero_le (Ne.symm zero)
      obtain ⟨sequence, _increasing, inside, tends⟩ := dense.exists_seq_strictMono_tendsto_of_lt positive
      have within : Tendsto sequence atTop (𝓝[Set.Iic query] query) :=
        tendsto_nhdsWithin_iff.mpr ⟨tends,
          Filter.Eventually.of_forall (fun index => (inside index).1.2.le)⟩
      have firstContinuous : ContinuousWithinAt first (Set.Iic query) query := by
        apply continuousWithinAt_pi.mpr
        intro particle
        exact (firstAdmissible.positionContinuous particle).continuousWithinAt.prodMk
          (firstAdmissible.velocityLeftContinuous particle query)
      have secondContinuous : ContinuousWithinAt second (Set.Iic query) query := by
        apply continuousWithinAt_pi.mpr
        intro particle
        exact (secondAdmissible.positionContinuous particle).continuousWithinAt.prodMk
          (secondAdmissible.velocityLeftContinuous particle query)
      apply tendsto_nhds_unique (firstContinuous.tendsto.comp within)
      apply (secondContinuous.tendsto.comp within).congr'
      exact Filter.Eventually.of_forall (fun index =>
        (tested (sequence index) (inside index).2 ((inside index).1.2.le.trans bounded)).symm)

/-- Fixed-query AE measurable actual families have a null-measurable
closed-history equality event, provided their own paths are admissible
almost everywhere. Only countably many queries are used in the proof. -/
theorem nullMeasurableSet_trajectoryPrefixEquivalent
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    {d N : ℕ} {epsilon : ℝ} (first second : X → RawTrajectory d N)
    (firstMeasurable : ∀ query, AEMeasurable (fun initial => first initial query) measure)
    (secondMeasurable : ∀ query, AEMeasurable (fun initial => second initial query) measure)
    (firstAdmissible : ∀ᵐ initial ∂measure, AdmissibleTrajectory epsilon (first initial))
    (secondAdmissible : ∀ᵐ initial ∂measure, AdmissibleTrajectory epsilon (second initial))
    (horizon : ℝ≥0) :
    NullMeasurableSet {initial | TrajectoryPrefixEquivalent horizon (first initial) (second initial)} measure := by
  obtain ⟨queries, countable, dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  haveI : Countable queries := countable.to_subtype
  have initialMeasurable := nullMeasurableSet_eq_fun (firstMeasurable 0) (secondMeasurable 0)
  have queryMeasurable (query : queries) :
      NullMeasurableSet {initial | query.1 ≤ horizon → first initial query.1 = second initial query.1} measure := by
    by_cases bounded : query.1 ≤ horizon
    · simpa only [bounded, true_implies] using
        nullMeasurableSet_eq_fun (firstMeasurable query.1) (secondMeasurable query.1)
    · simpa only [bounded, false_implies, Set.ofPred_true] using
        (MeasurableSet.univ.nullMeasurableSet : NullMeasurableSet (Set.univ : Set X) measure)
  have tested := initialMeasurable.inter (NullMeasurableSet.iInter queryMeasurable)
  apply tested.congr
  filter_upwards [firstAdmissible, secondAdmissible] with initial firstGood secondGood
  apply propext
  change initial ∈ ({x | first x 0 = second x 0} ∩
    ⋂ query : queries, {x | query.1 ≤ horizon → first x query.1 = second x query.1}) ↔
    TrajectoryPrefixEquivalent horizon (first initial) (second initial)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [trajectoryPrefixEquivalent_iff_dense_queries firstGood secondGood queries dense]
  simp only [Subtype.forall]

end
end Boltzmann.HardSphere
