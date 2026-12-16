module

public import Boltzmann.Molecule.Definition75ClosedScheduleTimeDomain

/-!
# Proposition 7.5: dynamic windowing is exact final-state restriction

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. This module connects the existing compatible
unwindowed schedule to the existing dynamic-lower closed-window schedule.
Every prefix of the latter is exactly the corresponding unwindowed prefix
restricted to its already defined dynamic prefix set.

The proof uses the exact mutation preimage of the successor prefix, not an
assumed support property. Earlier stored times and their predecessor
readers are preserved. The new time is the actual compatible output time,
and its lower endpoint is unchanged by the current mutation. Consequently
the successor restriction is the previous restriction together with the
literal state-dependent output window.

At the complete schedule, this is restriction by the existing closed
schedule-time domain through the final state's actual time projection.
All fixed-end compatibility, layers, tau, tMin, epsilon, and zFixed are
retained. No fullness, normalization, finite-mass, or independence premise
is used. The result is not a replacement of the strict domains (7.5) or
(7.12) by closed windows, nor a complete Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- A private measure-theoretic step: an exact local cutoff law propagates
through forward composition without any Markov or finiteness assumption. -/
private theorem restrict_comp_eq_comp_restrict
    {State : Type*} [MeasurableSpace State]
    (previous next windowedNext : Kernel State State)
    (oldSet nextSet : Set State)
    (hold : MeasurableSet oldSet) (hnext : MeasurableSet nextSet)
    (hstep : ∀ state : State,
      (next state).restrict nextSet =
        if state ∈ oldSet then windowedNext state else 0) :
    (next ∘ₖ previous).restrict hnext =
      windowedNext ∘ₖ (previous.restrict hold) := by
  classical
  apply Kernel.ext
  intro state
  apply Measure.ext
  intro set hset
  rw [Kernel.restrict_apply, Measure.restrict_apply hset,
    Kernel.comp_apply' _ _ _ (hset.inter hnext),
    Kernel.comp_apply' _ _ _ hset, Kernel.restrict_apply,
    ← lintegral_indicator hold]
  apply lintegral_congr
  intro middle
  have h := congrArg (fun measure : Measure State ↦ measure set) (hstep middle)
  rw [Measure.restrict_apply hset] at h
  by_cases hmiddle : middle ∈ oldSet <;> simpa [hmiddle] using h

namespace RawIncidence

variable {M : RawIncidence}

/-- The exact unwindowed current transition, restricted to the successor
prefix, is the dynamic transition when the source satisfies the old prefix
and zero otherwise. All causal content comes from the proved mutation
preimage identity for these actual state and output carriers. -/
private theorem scheduledAtom_restrict_dynamicPrefix
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    (definition73ScheduledFixedStateAtomKernel presentations hpath schedule
      epsilon zFixed index state).restrict
        (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.succ) =
      if state ∈ definition75DynamicLowerScheduledFixedStatePrefixSet
          schedule layers tau tMin zFixed index.castSucc then
        definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index state
      else 0 := by
  classical
  let presentation := presentations (schedule.atomAt index)
  let oldSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
      tau tMin zFixed index.castSucc
  let nextSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
      tau tMin zFixed index.succ
  let window : Set (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet zFixed layers
      tau (definition75ScheduledDynamicLowerTime schedule tMin index state)
  let update : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
      Definition73FixedPhaseTimeState d M zFixed :=
    fun output ↦ presentation.definition73UpdateFixedPhaseTimeState hpath
      zFixed (state, output)
  have hupdate : Measurable update :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState hpath zFixed).comp
      (measurable_const.prodMk measurable_id)
  have hnext : MeasurableSet nextSet :=
    measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
      schedule layers tau tMin zFixed index.succ
  have hupdateSet : ∀ output, update output ∈ nextSet ↔
      state ∈ oldSet ∧ output ∈ window := by
    intro output
    exact definition73UpdateFixedPhaseTimeState_mem_dynamicLowerScheduledPrefix_succ_iff
      presentations hpath schedule layers tau tMin zFixed index state output
  have hpreimage : update ⁻¹' nextSet =
      if state ∈ oldSet then window else ∅ := by
    ext output
    change update output ∈ nextSet ↔
      output ∈ (if state ∈ oldSet then window else ∅)
    rw [hupdateSet output]
    by_cases hstate : state ∈ oldSet <;> simp [hstate]
  have hunwindowed :
      definition73ScheduledFixedStateAtomKernel presentations hpath schedule
          epsilon zFixed index state =
        (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state).map
          update :=
    presentation.definition73CompatibleAtomStateUpdateKernel_apply
      hpath epsilon zFixed state
  have hwindowed :
      definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
          schedule layers tau tMin epsilon zFixed index state =
        ((presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state).restrict
          window).map update := by
    rw [definition75DynamicLowerScheduledFixedStateAtomKernel_apply,
      definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel_apply]
  change (definition73ScheduledFixedStateAtomKernel presentations hpath schedule
      epsilon zFixed index state).restrict nextSet =
    if state ∈ oldSet then
      definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index state else 0
  rw [hunwindowed, Measure.restrict_map hupdate hnext, hpreimage]
  by_cases hstate : state ∈ oldSet
  · simp only [ite_eq_left hstate, hwindowed]
  · simp only [ite_eq_right hstate, Measure.restrict_empty, Measure.map_zero]

/-- Every actual dynamic-lower prefix is precisely the unwindowed compatible
prefix restricted by the existing exact prefix condition on its final
state. This identifies measures, not only support or total mass. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_eq_restrict
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed count =
      (definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
        epsilon zFixed count).restrict
          (measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
            schedule layers tau tMin zFixed count) := by
  induction count using Fin.induction with
  | zero =>
      apply Kernel.ext
      intro state
      rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_zero,
        definition73ScheduledFixedStatePrefixKernel_zero,
        Kernel.restrict_apply,
        definition75DynamicLowerScheduledFixedStatePrefixSet_zero,
        Measure.restrict_univ]
  | succ index ih =>
      rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_succ,
        definition73ScheduledFixedStatePrefixKernel_succ, ih]
      exact (restrict_comp_eq_comp_restrict
        (definition73ScheduledFixedStatePrefixKernel presentations hpath
          schedule epsilon zFixed index.castSucc)
        (definition73ScheduledFixedStateAtomKernel presentations hpath
          schedule epsilon zFixed index)
        (definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index)
        (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.castSucc)
        (definition75DynamicLowerScheduledFixedStatePrefixSet schedule layers
          tau tMin zFixed index.succ)
        (measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
          schedule layers tau tMin zFixed index.castSucc)
        (measurableSet_definition75DynamicLowerScheduledFixedStatePrefixSet
          schedule layers tau tMin zFixed index.succ)
        (scheduledAtom_restrict_dynamicPrefix presentations hpath schedule
          layers tau tMin epsilon zFixed index)).symm

/-- At every initial fixed state, the complete dynamic-lower measure is the
actual unwindowed complete measure restricted by the literal closed
schedule-time domain through the final time projection. No arbitrary
initial seed time is used as a lower bound at the first schedule position. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_apply_eq_restrict_closedTimeDomain
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state =
      (definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed state).restrict
          ((fun final : Definition73FixedPhaseTimeState d M zFixed ↦ final.2) ⁻¹'
            definition75ClosedScheduleTimeDomain schedule layers tau tMin) := by
  rw [definition75DynamicLowerScheduledFixedStateKernel_eq_lastPrefix,
    definition73ScheduledFixedStateKernel_eq_lastPrefix,
    definition75DynamicLowerScheduledFixedStatePrefixKernel_eq_restrict,
    Kernel.restrict_apply,
    ← definition75DynamicLowerScheduledFixedStateSet_eq_lastPrefix,
    definition75DynamicLowerScheduledFixedStateSet_eq_time_preimage]

end RawIncidence

end

end Boltzmann.Molecule
