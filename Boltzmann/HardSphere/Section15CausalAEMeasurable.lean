module

public import Boltzmann.HardSphere.Section15CausalAEWordChoice
public import Boltzmann.HardSphere.Section15CausalAECommonDomain
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual causal flow measurability from finite physical word branches

Source: Definition 4.3 and Appendix A. The genuine causal sources give
countably many measurable disjoint priority cells on ONE initial good
domain. Their maps equal the supplied realization's actual trajectory.
A single jointly measurable real-query extension therefore agrees before
ALL nonnegative query times and ALL arbitrary exceptional-state fallbacks.
Fixed-query and product-measure AE measurability follow, without assuming
flow measurability or certifying any exceptional-state fallback.

AE realization and finite histories remain explicit upstream inputs.
No old Definition-4.3 context, new dynamics existence, forward null-image,
integral, semigroup or equation-(3.20) conclusion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization
noncomputable section
open Classical Boltzmann.Molecule MeasureTheory Set Section15
open scoped NNReal

variable {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (realization : ModifiedDynamicsAERealization (d := d) (N := M.lineCount) epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma))
  (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)

include hd he reading Lambda Gamma realization finiteHistory

set_option maxHeartbeats 600000 in
/-- A countable measurable, source-disjoint cover of the actual common
good domain, with the SAME word values equal to every raw totalization. -/
theorem section15_exists_causalAE_measurable_priority_sources :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ realization.exceptionalᶜ ∧
        ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
          let cells := fun index : ℕ => good ∩
            {initial | ((0, (query : ℝ)), initial) ∈
              section15CausalAEWordPrioritySource he reading Lambda Gamma labels index}
          (∀ index, MeasurableSet (cells index)) ∧
          Pairwise (fun i j => Disjoint (cells i) (cells j)) ∧
          (⋃ index : ℕ, cells index) = good ∧
          ∀ index initial, initial ∈ cells index →
            ∀ fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount,
              section15CausalPhysicalWordBranch he reading Lambda Gamma labels 0 (query : ℝ)
                (definition73CollisionWordNatEnumeration M index) [] initial =
                  realization.flowMapWithFallback fallback query initial := by
  obtain ⟨good, measurableGood, fullGood, outsideGood, law⟩ :=
    realization.section15_exists_measurable_causalAE_commonGoodDomain
      hd he reading Lambda Gamma finiteHistory
  refine ⟨good, measurableGood, fullGood, outsideGood, ?_⟩
  intro query labels
  dsimp only
  refine ⟨fun index => measurableGood.inter
    ((measurableSet_section15CausalAEWordPrioritySource he reading Lambda Gamma labels index).preimage
      (measurable_const.prodMk measurable_id)), ?_, ?_, ?_⟩
  · intro first second different
    apply Set.disjoint_left.mpr
    intro initial firstIn secondIn
    exact Set.disjoint_left.mp
      (section15CausalAEWordPrioritySource_pairwise he reading Lambda Gamma labels different)
      firstIn.2 secondIn.2
  · ext initial
    constructor
    · intro member
      obtain ⟨index, member⟩ := Set.mem_iUnion.mp member
      exact member.1
    · intro member
      have covered : ((0, (query : ℝ)), initial) ∈
          ⋃ index, section15CausalAEWordPrioritySource he reading Lambda Gamma labels index := by
        rw [section15CausalAEWordPrioritySource_iUnion]
        exact (law initial member query labels).1
      obtain ⟨index, inside⟩ := Set.mem_iUnion.mp covered
      exact Set.mem_iUnion.mpr ⟨index, member, inside⟩
  · intro index initial member fallback
    have priority : ((0, (query : ℝ)), initial) ∈
        section15CausalAEWordPrioritySource he reading Lambda Gamma labels index := member.2
    have source := section15CausalAEWordPrioritySource_subset (d := d)
      he reading Lambda Gamma labels index (a := ((0, (query : ℝ)), initial)) priority
    change initial ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
      labels 0 (query : ℝ) (definition73CollisionWordNatEnumeration M index) []).source at source
    exact (law initial member.1 query labels).2
      (definition73CollisionWordNatEnumeration M index) source fallback

/-- ONE joint measurable extension on the original physical carrier agrees
on the same measurable initial domain before all query and fallback choices. -/
theorem section15_exists_measurable_causalAE_query_extension :
    ∃ (good : Set (Configuration d M.lineCount))
      (extension : ℝ × Configuration d M.lineCount → Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ realization.exceptionalᶜ ∧
      Measurable extension ∧
      ∀ initial ∈ good, ∀ (query : ℝ≥0)
        (fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount),
        extension ((query : ℝ), initial) = realization.flowMapWithFallback fallback query initial := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  obtain ⟨choice, measurableChoice, admitted⟩ :=
    exists_measurable_section15CausalAEWordChoice (d := d) he reading Lambda Gamma labels
  obtain ⟨good, measurableGood, fullGood, outsideGood, law⟩ :=
    realization.section15_exists_measurable_causalAE_commonGoodDomain
      hd he reading Lambda Gamma finiteHistory
  let extension (state : ℝ × Configuration d M.lineCount) := choice ((0, state.1), state.2)
  refine ⟨good, extension, measurableGood, fullGood, outsideGood,
    measurableChoice.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd), ?_⟩
  intro initial member query fallback
  obtain ⟨word, source, selected⟩ := admitted ((0, (query : ℝ)), initial)
    (law initial member query labels).1
  exact selected.trans ((law initial member query labels).2 word source fallback)

/-- Each fixed original query is AE measurable for EVERY arbitrary raw
fallback; no fallback measurability or bad-state certificate is required. -/
theorem section15_aemeasurable_causalAEFlowMapWithFallback
    (fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount)
    (query : ℝ≥0) :
    AEMeasurable (realization.flowMapWithFallback fallback query) volume := by
  obtain ⟨good, extension, _, fullGood, _, measurableExtension, agrees⟩ :=
    realization.section15_exists_measurable_causalAE_query_extension
      hd he reading Lambda Gamma finiteHistory
  have measurableQuery : Measurable (fun initial => extension ((query : ℝ), initial)) :=
    measurableExtension.comp (measurable_const.prodMk measurable_id)
  apply measurableQuery.aemeasurable.congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp fullGood] with initial member
  exact agrees initial (by simpa only [Set.mem_compl_iff, not_not] using member) query fallback

/-- The existing identity-fallback raw flow, not a replacement error map. -/
theorem section15_aemeasurable_causalAEFlowMap (query : ℝ≥0) :
    AEMeasurable (realization.flowMap query) volume :=
  realization.section15_aemeasurable_causalAEFlowMapWithFallback hd he reading Lambda Gamma
    finiteHistory (fun _ state => state) query

/-- Joint nonnegative-query/input AE measurability comes from pulling back
the ONE initial null set, not from an uncountable union over query times. -/
theorem section15_aemeasurable_causalAEFlowMapWithFallback_joint
    (queryMeasure : Measure ℝ≥0)
    (fallback : ℝ≥0 → Configuration d M.lineCount → Configuration d M.lineCount) :
    AEMeasurable
      (fun state : ℝ≥0 × Configuration d M.lineCount =>
        realization.flowMapWithFallback fallback state.1 state.2)
      (queryMeasure.prod volume) := by
  obtain ⟨good, extension, _, fullGood, _, measurableExtension, agrees⟩ :=
    realization.section15_exists_measurable_causalAE_query_extension
      hd he reading Lambda Gamma finiteHistory
  have joint : Measurable (fun state : ℝ≥0 × Configuration d M.lineCount =>
      extension ((state.1 : ℝ), state.2)) :=
    measurableExtension.comp ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd)
  apply joint.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (measure_eq_zero_iff_ae_notMem.mp fullGood)] with state member
  exact agrees state.2 (by simpa only [Set.mem_compl_iff, not_not] using member) state.1 fallback

/-- Joint AE measurability of the unchanged existing causal raw flow. -/
theorem section15_aemeasurable_causalAEFlowMap_joint (queryMeasure : Measure ℝ≥0) :
    AEMeasurable (fun state : ℝ≥0 × Configuration d M.lineCount => realization.flowMap state.1 state.2)
      (queryMeasure.prod volume) :=
  realization.section15_aemeasurable_causalAEFlowMapWithFallback_joint hd he reading Lambda Gamma
    finiteHistory queryMeasure (fun _ state => state)

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
