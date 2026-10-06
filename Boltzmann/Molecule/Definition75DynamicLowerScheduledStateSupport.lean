module

public import Boltzmann.Molecule.Definition75DynamicLowerScheduledStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: support of the dynamic-lower scheduled state kernel

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  The preceding scheduled kernel evaluates the lower
endpoint at the current state: schedule index zero reads the original
`tMin`, while every positive index reads the stored time of its immediate
schedule predecessor.  This module records the exact self-dependent support
set selected by those kernels and propagates it through every bounded prefix.

The key pointwise step preserves two coordinates for every earlier schedule
position: its own stored time and the predecessor coordinate from which its
dynamic lower endpoint is read.  The current coordinate is handled separately
by exact own-time readback and the theorem saying that its own lower endpoint
is stable under its mutation.  Thus no termwise statement is extracted from
an aggregate measure identity.

All windows here are the literal closed windows used by the kernel.  Hence the
resulting chronology is non-strict and this module does not identify it with
the strict domain in (7.12).  No layer-compatibility hypothesis is needed:
an impossible branch may simply lose all mass.  There is no normalization,
Markov claim, atom deletion or reindexing, strict/closed almost-everywhere
replacement, equation (7.13), equation (7.15), or Proposition 7.5 conclusion.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

open Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-! ## The exact self-dependent set at one schedule index -/

/-- States whose stored time at `index` lies in that atom's closed layer
window and is no earlier than the dynamic lower endpoint evaluated on the
same state. -/
def definition75DynamicLowerScheduledFixedStateIndexSet {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  {state |
    state.2 (schedule.atomAt index) ∈
      definition75ClosedInductionTimeWindow layers tau
        (schedule.atomAt index)
        (definition75ScheduledDynamicLowerTime schedule tMin index state)}

/-- Pointwise interpretation of the one-index self-dependent support set. -/
theorem mem_definition75DynamicLowerScheduledFixedStateIndexSet_iff
    {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {index : Fin M.atomCount}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75DynamicLowerScheduledFixedStateIndexSet schedule
        layers tau tMin zFixed index ↔
      state.2 (schedule.atomAt index) ∈
        definition75ClosedInductionTimeWindow layers tau
          (schedule.atomAt index)
          (definition75ScheduledDynamicLowerTime schedule tMin index state) :=
  Iff.rfl

/-- The self-dependent one-index condition is measurable on the exact fixed
phase--time state carrier. -/
theorem measurableSet_definition75DynamicLowerScheduledFixedStateIndexSet
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    MeasurableSet
      (definition75DynamicLowerScheduledFixedStateIndexSet schedule layers
        tau tMin zFixed index) := by
  let time : Definition73FixedPhaseTimeState d M zFixed → ℝ :=
    fun state ↦ state.2 (schedule.atomAt index)
  have htime : Measurable time :=
    (measurable_pi_apply (schedule.atomAt index)).comp measurable_snd
  have hlower : Measurable
      (definition75ScheduledDynamicLowerTime
        (d := d) (zFixed := zFixed) schedule tMin index) :=
    measurable_definition75ScheduledDynamicLowerTime schedule tMin index
  change MeasurableSet
    {state |
      ((definition75AtomLayerLowerTime layers tau (schedule.atomAt index) ≤
          time state ∧
        time state ≤
          definition75AtomLayerUpperTime layers tau (schedule.atomAt index)) ∧
        definition75ScheduledDynamicLowerTime schedule tMin index state ≤
          time state)}
  exact
    ((measurableSet_le measurable_const htime).inter
      (measurableSet_le htime measurable_const)).inter
        (measurableSet_le hlower htime)

/-! ## Exact bounded-prefix sets -/

/-- States satisfying the self-dependent dynamic-window condition at every
schedule position strictly before `count`.  The bounded count carrier retains
both the empty and full prefixes. -/
def definition75DynamicLowerScheduledFixedStatePrefixSet {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  ⋂ index : Fin M.atomCount,
    if index.1 < count.1 then
      definition75DynamicLowerScheduledFixedStateIndexSet schedule layers tau
        tMin zFixed index
    else
      univ

/-- Membership in a dynamic prefix is precisely the pointwise condition at
each active schedule index. -/
theorem mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff
    {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {count : Fin (M.atomCount + 1)}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed count ↔
      ∀ index : Fin M.atomCount, index.1 < count.1 →
        state.2 (schedule.atomAt index) ∈
          definition75ClosedInductionTimeWindow layers tau
            (schedule.atomAt index)
            (definition75ScheduledDynamicLowerTime schedule tMin index
              state) := by
  simp [definition75DynamicLowerScheduledFixedStatePrefixSet,
    definition75DynamicLowerScheduledFixedStateIndexSet]

/-- The empty dynamic schedule prefix imposes no condition. -/
@[simp]
theorem definition75DynamicLowerScheduledFixedStatePrefixSet_zero {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed (0 : Fin (M.atomCount + 1)) = univ := by
  ext state
  simp [mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff]

/-- Exact successor membership adds just the self-dependent condition at the
new schedule index. -/
theorem mem_definition75DynamicLowerScheduledFixedStatePrefixSet_succ_iff
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed index.succ ↔
      state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet schedule
          layers tau tMin zFixed index.castSucc ∧
        state ∈ definition75DynamicLowerScheduledFixedStateIndexSet schedule
          layers tau tMin zFixed index := by
  rw [mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff,
    mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff,
    mem_definition75DynamicLowerScheduledFixedStateIndexSet_iff]
  constructor
  · intro hstate
    constructor
    · intro earlier hearlier
      exact hstate earlier (lt_trans hearlier (Nat.lt_succ_self index.1))
    · exact hstate index (Nat.lt_succ_self index.1)
  · rintro ⟨hprefix, hcurrent⟩ earlier hearlier
    have hle : earlier.1 ≤ index.1 := Nat.le_of_lt_succ hearlier
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hprefix earlier hlt
    · have hatom : earlier = index := Fin.ext heq
      subst earlier
      exact hcurrent

/-- Set-level successor decomposition of the dynamic prefix. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixSet_succ {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.succ =
      definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.castSucc ∩
        definition75DynamicLowerScheduledFixedStateIndexSet schedule layers
          tau tMin zFixed index := by
  ext state
  exact mem_definition75DynamicLowerScheduledFixedStatePrefixSet_succ_iff
    schedule layers tau tMin zFixed index state

/-- Every bounded dynamic-prefix set is measurable. -/
theorem measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    MeasurableSet
      (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
        tau tMin zFixed count) := by
  unfold definition75DynamicLowerScheduledFixedStatePrefixSet
  apply MeasurableSet.iInter
  intro index
  by_cases hindex : index.1 < count.1
  · rw [ite_eq_left hindex]
    exact measurableSet_definition75DynamicLowerScheduledFixedStateIndexSet
      schedule layers tau tMin zFixed index
  · rw [ite_eq_right hindex]
    exact MeasurableSet.univ

/-! ## Exact noninterference under the current mutation -/

/-- Updating a strictly later schedule atom preserves an earlier index's
dynamic lower endpoint.  In the positive-index case this uses the second
noninterference coordinate: the earlier index's predecessor is also strictly
before, and hence distinct from, the atom being updated. -/
theorem definition75ScheduledDynamicLowerTime_update_later
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (earlier current : Fin M.atomCount)
    (hearlier : earlier < current)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt current)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :
    definition75ScheduledDynamicLowerTime schedule tMin earlier
        ((presentations (schedule.atomAt current))
          |>.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output)) =
      definition75ScheduledDynamicLowerTime schedule tMin earlier state := by
  cases hprevious : definition75ScheduledPreviousIndex earlier with
  | none =>
      have hzero : earlier.1 = 0 :=
        (definition75ScheduledPreviousIndex_eq_none_iff earlier).mp hprevious
      rw [definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
          schedule tMin earlier _ hzero,
        definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
          schedule tMin earlier state hzero]
  | some previous =>
      rw [definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
          earlier previous _ hprevious,
        definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
          earlier previous state hprevious]
      have hpreviousCurrent : previous < current :=
        lt_trans (definition75ScheduledPreviousIndex_lt hprevious) hearlier
      have hne : schedule.atomAt previous ≠ schedule.atomAt current := by
        intro heq
        exact hpreviousCurrent.ne (schedule.atomAt.injective heq)
      exact
        (presentations (schedule.atomAt current))
          |>.definition73UpdateFixedPhaseTimeState_time_of_ne hpath zFixed
            (state, output) hne

/-- Updating the current atom preserves the complete earlier dynamic prefix.
For each earlier position both its own coordinate and the coordinate read by
its lower endpoint are unchanged. -/
theorem definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledOldPrefix_iff
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :
    (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
        hpath zFixed (state, output) ∈
        definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.castSucc ↔
      state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed index.castSucc := by
  rw [mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff,
    mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff]
  constructor <;> intro hstate earlier hearlier
  · rw [← definition75ScheduledDynamicLowerTime_update_later presentations
        hpath schedule tMin zFixed earlier index hearlier state output]
    rw [← (presentations (schedule.atomAt index))
      |>.definition73UpdateFixedPhaseTimeState_time_of_ne hpath zFixed
        (state, output) (by
          intro heq
          have hindex : earlier = index := schedule.atomAt.injective heq
          subst earlier
          exact (Nat.lt_irrefl index.1) hearlier)]
    exact hstate earlier hearlier
  · rw [definition75ScheduledDynamicLowerTime_update_later presentations
        hpath schedule tMin zFixed earlier index hearlier state output]
    rw [(presentations (schedule.atomAt index))
      |>.definition73UpdateFixedPhaseTimeState_time_of_ne hpath zFixed
        (state, output) (by
          intro heq
          have hindex : earlier = index := schedule.atomAt.injective heq
          subst earlier
          exact (Nat.lt_irrefl index.1) hearlier)]
    exact hstate earlier hearlier

/-- Exact preimage of the current self-dependent condition.  Own-time
readback supplies the output time, while current-lower stability replaces the
updated state's lower endpoint by the source state's endpoint. -/
theorem definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledIndexSet_iff
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :
    (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
        hpath zFixed (state, output) ∈
        definition75DynamicLowerScheduledFixedStateIndexSet schedule layers
          tau tMin zFixed index ↔
      output.1.2 ∈ definition75ClosedInductionTimeWindow layers tau
        (schedule.atomAt index)
        (definition75ScheduledDynamicLowerTime schedule tMin index state) := by
  rw [mem_definition75DynamicLowerScheduledFixedStateIndexSet_iff,
    (presentations (schedule.atomAt index))
      |>.definition73UpdateFixedPhaseTimeState_time_self hpath zFixed
        (state, output),
    definition75ScheduledDynamicLowerTime_update_current presentations hpath
      schedule tMin zFixed index state output]

/-- The exact mutation preimage of the successor dynamic prefix. -/
theorem definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledPrefix_succ_iff
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :
    (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
        hpath zFixed (state, output) ∈
        definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.succ ↔
      state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet schedule
          layers tau tMin zFixed index.castSucc ∧
        output.1.2 ∈ definition75ClosedInductionTimeWindow layers tau
          (schedule.atomAt index)
          (definition75ScheduledDynamicLowerTime schedule tMin index state) := by
  rw [mem_definition75DynamicLowerScheduledFixedStatePrefixSet_succ_iff,
    definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledOldPrefix_iff
      presentations hpath schedule layers tau tMin zFixed index state output,
    definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledIndexSet_iff
      presentations hpath schedule layers tau tMin zFixed index state output]

/-! ## One-step support -/

/-- One scheduled dynamic-lower atom transition is concentrated on its
self-dependent current-index condition. -/
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_indexSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (source : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index source
      (definition75DynamicLowerScheduledFixedStateIndexSet schedule layers tau
        tMin zFixed index)ᶜ = 0 := by
  let presentation := presentations (schedule.atomAt index)
  let indexSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStateIndexSet schedule layers tau
      tMin zFixed index
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet zFixed layers
      tau (definition75ScheduledDynamicLowerTime schedule tMin index source)
  let update :
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
        Definition73FixedPhaseTimeState d M zFixed :=
    fun output ↦
      presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        (source, output)
  have hindex : MeasurableSet indexSet :=
    measurableSet_definition75DynamicLowerScheduledFixedStateIndexSet
      schedule layers tau tMin zFixed index
  have hupdate : Measurable update :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  have hpreimage : update ⁻¹' indexSetᶜ = outputSetᶜ := by
    ext output
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr
      (definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledIndexSet_iff
        presentations hpath schedule layers tau tMin zFixed index source
          output)
  unfold definition75DynamicLowerScheduledFixedStateAtomKernel
  rw [definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply,
    Measure.map_apply hupdate hindex.compl, hpreimage]
  exact
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply_compl
      (schedule.atomAt index) presentation layers tau epsilon zFixed
      (definition75ScheduledDynamicLowerTime schedule tMin index)
      (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)
      source

/-- If the source satisfies the old dynamic prefix, the current update gives
zero mass to states violating that same prefix. -/
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_oldPrefix_of_mem
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (source : Definition73FixedPhaseTimeState d M zFixed)
    (hsource : source ∈
      definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index source
      (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc)ᶜ = 0 := by
  let presentation := presentations (schedule.atomAt index)
  let oldSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
      tMin zFixed index.castSucc
  let update :
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
        Definition73FixedPhaseTimeState d M zFixed :=
    fun output ↦
      presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        (source, output)
  have hold : MeasurableSet oldSet :=
    measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
      schedule layers tau tMin zFixed index.castSucc
  have hupdate : Measurable update :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  have hempty : update ⁻¹' oldSetᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro output houtput
    exact houtput
      ((definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledOldPrefix_iff
        presentations hpath schedule layers tau tMin zFixed index source
          output).2 hsource)
  unfold definition75DynamicLowerScheduledFixedStateAtomKernel
  rw [definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply,
    Measure.map_apply hupdate hold.compl, hempty, measure_empty]

/-- One scheduled atom transition carries an old-prefix source into a measure
concentrated on the exact successor dynamic prefix. -/
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_prefixSet_succ_of_mem
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (source : Definition73FixedPhaseTimeState d M zFixed)
    (hsource : source ∈
      definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index source
      (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.succ)ᶜ = 0 := by
  rw [definition75DynamicLowerScheduledFixedStatePrefixSet_succ, compl_inter]
  exact measure_union_null
    (definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_oldPrefix_of_mem
      presentations hpath schedule layers tau tMin epsilon zFixed index source
        hsource)
    (definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_indexSet
      presentations hpath schedule layers tau tMin epsilon zFixed index source)

/-! ## Support of every composed prefix -/

/-- Every bounded dynamic-lower scheduled prefix is concentrated on its exact
self-dependent prefix set. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_apply_compl_prefixSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1))
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed count state
      (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed count)ᶜ = 0 := by
  induction count using Fin.induction with
  | zero =>
      rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_zero,
        definition75DynamicLowerScheduledFixedStatePrefixSet_zero]
      simp
  | succ index ih =>
      let oldKernel :=
        definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc
      let nextKernel :=
        definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index
      let oldSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
        definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.castSucc
      let nextSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
        definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.succ
      have hnext : MeasurableSet nextSet :=
        measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
          schedule layers tau tMin zFixed index.succ
      have holdAE : ∀ᵐ middle ∂oldKernel state, middle ∈ oldSet := by
        exact mem_ae_iff.mpr ih
      rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_succ_apply,
        Measure.bind_apply hnext.compl (Kernel.aemeasurable _),
        lintegral_eq_zero_iff (Kernel.measurable_coe nextKernel hnext.compl)]
      filter_upwards [holdAE] with middle hmiddle
      exact
        definition75DynamicLowerScheduledFixedStateAtomKernel_apply_compl_prefixSet_succ_of_mem
          presentations hpath schedule layers tau tMin epsilon zFixed index
            middle hmiddle

/-- A dynamic prefix fiber has the same mass on its exact support as on the
whole state space.  This common mass is not asserted to be one. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_apply_prefixSet_eq_univ
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1))
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed count state
      (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed count) =
      definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed count state univ := by
  let kernelMeasure :=
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
      hpath schedule layers tau tMin epsilon zFixed count state
  let prefixSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
      tMin zFixed count
  have hprefix : MeasurableSet prefixSet :=
    measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
      schedule layers tau tMin zFixed count
  have hcompl : kernelMeasure prefixSetᶜ = 0 :=
    definition75DynamicLowerScheduledFixedStatePrefixKernel_apply_compl_prefixSet
      presentations hpath schedule layers tau tMin epsilon zFixed count state
  calc
    kernelMeasure prefixSet =
        kernelMeasure prefixSet + kernelMeasure prefixSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (prefixSet ∪ prefixSetᶜ) :=
      (measure_union disjoint_compl_right hprefix.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

/-! ## Full dynamic-lower support -/

/-- States satisfying the self-dependent closed-window condition at every
actual position of the complete schedule. -/
def definition75DynamicLowerScheduledFixedStateSet {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  ⋂ index : Fin M.atomCount,
    definition75DynamicLowerScheduledFixedStateIndexSet schedule layers tau
      tMin zFixed index

/-- Membership in the full support is the exact self-dependent condition at
every schedule index. -/
theorem mem_definition75DynamicLowerScheduledFixedStateSet_iff
    {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75DynamicLowerScheduledFixedStateSet schedule layers tau
        tMin zFixed ↔
      ∀ index : Fin M.atomCount,
        state.2 (schedule.atomAt index) ∈
          definition75ClosedInductionTimeWindow layers tau
            (schedule.atomAt index)
            (definition75ScheduledDynamicLowerTime schedule tMin index
              state) := by
  simp [definition75DynamicLowerScheduledFixedStateSet,
    definition75DynamicLowerScheduledFixedStateIndexSet]

/-- The complete self-dependent support set is measurable. -/
theorem measurableSet_definition75DynamicLowerScheduledFixedStateSet
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet
      (definition75DynamicLowerScheduledFixedStateSet schedule layers tau
        tMin zFixed) := by
  unfold definition75DynamicLowerScheduledFixedStateSet
  exact MeasurableSet.iInter fun index ↦
    measurableSet_definition75DynamicLowerScheduledFixedStateIndexSet
      schedule layers tau tMin zFixed index

/-- The complete self-dependent support is exactly the maximal bounded
prefix.  This includes the atom-free case, where both sets are `univ`. -/
theorem definition75DynamicLowerScheduledFixedStateSet_eq_lastPrefix
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
        zFixed =
      definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed (Fin.last M.atomCount) := by
  ext state
  rw [mem_definition75DynamicLowerScheduledFixedStateSet_iff,
    mem_definition75DynamicLowerScheduledFixedStatePrefixSet_iff]
  constructor
  · intro hstate index _
    exact hstate index
  · intro hstate index
    exact hstate index (by simp)

/-- The full dynamic-lower scheduled state kernel is concentrated on the
exact complete self-dependent closed-window support. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_apply_compl_fixedStateSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state
      (definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
        zFixed)ᶜ = 0 := by
  rw [definition75DynamicLowerScheduledFixedStateKernel_eq_lastPrefix,
    definition75DynamicLowerScheduledFixedStateSet_eq_lastPrefix]
  exact
    definition75DynamicLowerScheduledFixedStatePrefixKernel_apply_compl_prefixSet
      presentations hpath schedule layers tau tMin epsilon zFixed
        (Fin.last M.atomCount) state

/-- The full kernel's mass on the exact complete support equals its total
mass.  No normalization follows. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_apply_fixedStateSet_eq_univ
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state
      (definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
        zFixed) =
      definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state univ := by
  let kernelMeasure :=
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
      schedule layers tau tMin epsilon zFixed state
  let fullSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
      zFixed
  have hfull : MeasurableSet fullSet :=
    measurableSet_definition75DynamicLowerScheduledFixedStateSet schedule
      layers tau tMin zFixed
  have hcompl : kernelMeasure fullSetᶜ = 0 :=
    definition75DynamicLowerScheduledFixedStateKernel_apply_compl_fixedStateSet
      presentations hpath schedule layers tau tMin epsilon zFixed state
  calc
    kernelMeasure fullSet =
        kernelMeasure fullSet + kernelMeasure fullSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (fullSet ∪ fullSetᶜ) :=
      (measure_union disjoint_compl_right hfull.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

end RawIncidence

end

end Boltzmann.Molecule
