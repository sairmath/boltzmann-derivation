module

public import Boltzmann.Molecule.Definition75DynamicLowerScheduledStateSupport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: the literal closed schedule-time domain

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.12)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  C680 describes the full support of the fixed-carrier
dynamic-lower scheduled kernel as a self-dependent set of phase--time
states.  This module separates its time-coordinate content on the literal
real atom-time carrier `Definition73RealAtomTimes M`.

The closed domain retains exactly three requirements: every scheduled atom
time lies in its closed layer band; the schedule position of value zero, if
one exists, is no earlier than the original `tMin`; and every represented
immediate predecessor time is no later than the current time.  The
zero-position clause is universally quantified, so the atom-free carrier is
handled without selecting a nonexistent first atom.

The bridge to C680 is exact through the final state's literal projection
`state.2`; no implementation carrier is silently identified with the time
domain.  All inequalities remain non-strict.  This module makes no
strict/almost-everywhere replacement and asserts no dynamic `ellMin`, atom
deletion, reindexing, normalization, physical selector, equation (7.15), or
Proposition 7.5 conclusion.
-/

namespace Boltzmann.Molecule

open MeasureTheory Set Classical

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Literal closed schedule-time conditions -/

/-- The non-strict chronology condition expressed through C678's represented
immediate-predecessor relation.  At schedule position zero there is no
predecessor and hence no inequality is fabricated. -/
def definition75ClosedScheduleAdjacentTimes
    (schedule : M.Definition73AtomLinearization)
    (times : Definition73RealAtomTimes M) : Prop :=
  ∀ index previous : Fin M.atomCount,
    definition75ScheduledPreviousIndex index = some previous →
      times (schedule.atomAt previous) ≤ times (schedule.atomAt index)

/-- The literal closed schedule-time domain on one real time per actual
atom.  Its three conjuncts are respectively the closed layer bands, the
original lower endpoint at the possible first index, and all immediate
predecessor inequalities. -/
def definition75ClosedScheduleTimeDomain
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ index : Fin M.atomCount,
      times (schedule.atomAt index) ∈
        Set.Icc
          (definition75AtomLayerLowerTime layers tau (schedule.atomAt index))
          (definition75AtomLayerUpperTime layers tau
            (schedule.atomAt index))) ∧
    (∀ index : Fin M.atomCount, index.1 = 0 →
      tMin ≤ times (schedule.atomAt index)) ∧
    definition75ClosedScheduleAdjacentTimes schedule times}

/-- Exact schedule-indexed membership formula.  The first-index condition is
vacuous, rather than instantiated, when `M.atomCount = 0`. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ClosedScheduleTimeDomain schedule layers tau tMin ↔
      (∀ index : Fin M.atomCount,
        times (schedule.atomAt index) ∈
          Set.Icc
            (definition75AtomLayerLowerTime layers tau
              (schedule.atomAt index))
            (definition75AtomLayerUpperTime layers tau
              (schedule.atomAt index))) ∧
      (∀ index : Fin M.atomCount, index.1 = 0 →
        tMin ≤ times (schedule.atomAt index)) ∧
      ∀ index previous : Fin M.atomCount,
        definition75ScheduledPreviousIndex index = some previous →
          times (schedule.atomAt previous) ≤
            times (schedule.atomAt index) :=
  Iff.rfl

/-- The same membership law written through the explicit measurable
schedule-coordinate equivalence from C333. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff_scheduleCoordinates
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ClosedScheduleTimeDomain schedule layers tau tMin ↔
      (∀ index : Fin M.atomCount,
        definition75ScheduleRealTimesMeasurableEquiv schedule times index ∈
          Set.Icc
            (definition75AtomLayerLowerTime layers tau
              (schedule.atomAt index))
            (definition75AtomLayerUpperTime layers tau
              (schedule.atomAt index))) ∧
      (∀ index : Fin M.atomCount, index.1 = 0 →
        tMin ≤
          definition75ScheduleRealTimesMeasurableEquiv schedule times index) ∧
      ∀ index previous : Fin M.atomCount,
        definition75ScheduledPreviousIndex index = some previous →
          definition75ScheduleRealTimesMeasurableEquiv schedule times previous ≤
            definition75ScheduleRealTimesMeasurableEquiv schedule times
              index := by
  exact mem_definition75ClosedScheduleTimeDomain_iff

/-- Exact actual-atom form of membership.  `indexOf` is retained in the two
clauses that intrinsically refer to schedule position, while every current
time and layer band is evaluated at the supplied actual atom. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff_actualAtom
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ClosedScheduleTimeDomain schedule layers tau tMin ↔
      (∀ atom : M.Atom,
        times atom ∈
          Set.Icc (definition75AtomLayerLowerTime layers tau atom)
            (definition75AtomLayerUpperTime layers tau atom)) ∧
      (∀ atom : M.Atom, (schedule.indexOf atom).1 = 0 →
        tMin ≤ times atom) ∧
      ∀ atom : M.Atom, ∀ previous : Fin M.atomCount,
        definition75ScheduledPreviousIndex (schedule.indexOf atom) =
            some previous →
          times (schedule.atomAt previous) ≤ times atom := by
  rw [mem_definition75ClosedScheduleTimeDomain_iff]
  constructor
  · rintro ⟨hband, hfirst, hadjacent⟩
    refine ⟨?_, ?_, ?_⟩
    · intro atom
      simpa using hband (schedule.indexOf atom)
    · intro atom hzero
      simpa using hfirst (schedule.indexOf atom) hzero
    · intro atom previous hprevious
      simpa using hadjacent (schedule.indexOf atom) previous hprevious
  · rintro ⟨hband, hfirst, hadjacent⟩
    refine ⟨?_, ?_, ?_⟩
    · intro index
      simpa using hband (schedule.atomAt index)
    · intro index hzero
      simpa using hfirst (schedule.atomAt index) (by simpa using hzero)
    · intro index previous hprevious
      simpa using hadjacent (schedule.atomAt index) previous
        (by simpa using hprevious)

/-! ## Measurability on the literal real carrier -/

/-- The represented adjacent-time condition is measurable.  Each apparent
implication is either one coordinate inequality or the whole space, according
to the fixed finite predecessor equality. -/
theorem measurableSet_definition75ClosedScheduleAdjacentTimes
    (schedule : M.Definition73AtomLinearization) :
    MeasurableSet
      {times : Definition73RealAtomTimes M |
        definition75ClosedScheduleAdjacentTimes schedule times} := by
  unfold definition75ClosedScheduleAdjacentTimes
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun index ↦
    MeasurableSet.iInter fun previous ↦ ?_
  by_cases hprevious :
      definition75ScheduledPreviousIndex index = some previous
  · simpa [hprevious] using
      (measurableSet_le
        (measurable_pi_apply (schedule.atomAt previous))
        (measurable_pi_apply (schedule.atomAt index)))
  · simp [hprevious]

/-- The literal closed schedule-time domain is Borel measurable in the
finite real product. -/
theorem measurableSet_definition75ClosedScheduleTimeDomain
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet
      (definition75ClosedScheduleTimeDomain schedule layers tau tMin) := by
  unfold definition75ClosedScheduleTimeDomain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · refine MeasurableSet.iInter fun index ↦ ?_
    exact measurableSet_Icc.preimage
      (measurable_pi_apply (schedule.atomAt index))
  apply MeasurableSet.inter
  · refine MeasurableSet.iInter fun index ↦ ?_
    by_cases hzero : index.1 = 0
    · simpa [hzero] using
        (measurableSet_le measurable_const
          (measurable_pi_apply (schedule.atomAt index)))
    · simp [hzero]
  · exact measurableSet_definition75ClosedScheduleAdjacentTimes schedule

/-! ## Exact bridge to C680's final-state support -/

/-- Membership in C680's complete self-dependent state support is exactly
membership of the final stored time function in the literal closed schedule
domain.  The phase fiber is untouched by this equivalence. -/
theorem mem_definition75DynamicLowerScheduledFixedStateSet_iff_time_mem
    {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75DynamicLowerScheduledFixedStateSet schedule layers tau
        tMin zFixed ↔
      state.2 ∈
        definition75ClosedScheduleTimeDomain schedule layers tau tMin := by
  rw [mem_definition75DynamicLowerScheduledFixedStateSet_iff,
    mem_definition75ClosedScheduleTimeDomain_iff]
  constructor
  · intro hstate
    refine ⟨?_, ?_, ?_⟩
    · intro index
      exact
        (mem_definition75ClosedInductionTimeWindow_iff.mp
          (hstate index)).1
    · intro index hzero
      have hlower :=
        (mem_definition75ClosedInductionTimeWindow_iff.mp
          (hstate index)).2
      rw [definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
        schedule tMin index state hzero] at hlower
      exact hlower
    · intro index previous hprevious
      have hlower :=
        (mem_definition75ClosedInductionTimeWindow_iff.mp
          (hstate index)).2
      rw [definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
        index previous state hprevious] at hlower
      exact hlower
  · rintro ⟨hband, hfirst, hadjacent⟩ index
    rw [mem_definition75ClosedInductionTimeWindow_iff]
    refine ⟨hband index, ?_⟩
    cases hprevious : definition75ScheduledPreviousIndex index with
    | none =>
        have hzero : index.1 = 0 :=
          (definition75ScheduledPreviousIndex_eq_none_iff index).mp hprevious
        rw [definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
          schedule tMin index state hzero]
        exact hfirst index hzero
    | some previous =>
        rw [definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
          index previous state hprevious]
        exact hadjacent index previous hprevious

/-- Preimage form of the exact implementation bridge.  This is a literal
set equality, not an ambient almost-everywhere identification. -/
theorem definition75FinalStateTime_preimage_closedScheduleTimeDomain
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (fun state : Definition73FixedPhaseTimeState d M zFixed ↦ state.2) ⁻¹'
        definition75ClosedScheduleTimeDomain schedule layers tau tMin =
      definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
        zFixed := by
  ext state
  exact
    (mem_definition75DynamicLowerScheduledFixedStateSet_iff_time_mem).symm

/-- State-set-first orientation of the same exact representation equality. -/
theorem definition75DynamicLowerScheduledFixedStateSet_eq_time_preimage
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerScheduledFixedStateSet schedule layers tau tMin
        zFixed =
      (fun state : Definition73FixedPhaseTimeState d M zFixed ↦ state.2) ⁻¹'
        definition75ClosedScheduleTimeDomain schedule layers tau tMin :=
  (definition75FinalStateTime_preimage_closedScheduleTimeDomain schedule layers
    tau tMin zFixed).symm

/-! ## Equivalent monotone schedule-coordinate form -/

/-- Immediate-predecessor inequalities are exactly monotonicity of the
schedule-coordinate time tuple.  When there are no atoms, both sides are
vacuous; the proof does not choose a first coordinate. -/
theorem definition75ClosedScheduleAdjacentTimes_iff_monotone
    (schedule : M.Definition73AtomLinearization)
    (times : Definition73RealAtomTimes M) :
    definition75ClosedScheduleAdjacentTimes schedule times ↔
      Monotone
        (definition75ScheduleRealTimesMeasurableEquiv schedule times) := by
  constructor
  · intro hadjacent
    unfold definition75ClosedScheduleAdjacentTimes at hadjacent
    change Monotone
      (fun index : Fin M.atomCount ↦ times (schedule.atomAt index))
    by_cases hzero : M.atomCount = 0
    · intro first
      exact Fin.elim0 (Fin.cast hzero first)
    · obtain ⟨n, hcount⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      let indexEquiv : Fin M.atomCount ≃o Fin n.succ :=
        Fin.castOrderIso hcount
      let coordinateTimes : Fin n.succ → ℝ :=
        fun index ↦ times (schedule.atomAt (indexEquiv.symm index))
      have hcoordinateTimes : Monotone coordinateTimes := by
        rw [Fin.monotone_iff_le_succ]
        intro previous
        exact hadjacent (indexEquiv.symm previous.succ)
          (indexEquiv.symm previous.castSucc)
            (definition75ScheduledPreviousIndex_eq_some_of_consecutive
              (by simp [indexEquiv]))
      intro first second hle
      simpa [coordinateTimes] using
        hcoordinateTimes (indexEquiv.monotone hle)
  · intro hmonotone index previous hprevious
    exact hmonotone (definition75ScheduledPreviousIndex_lt hprevious).le

/-- Consequently membership is equivalently: every closed layer band,
the universally guarded first-coordinate lower bound, and monotonicity of
the schedule times.  The guarded clause remains correct on the empty
carrier. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff_monotone
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ClosedScheduleTimeDomain schedule layers tau tMin ↔
      (∀ index : Fin M.atomCount,
        definition75ScheduleRealTimesMeasurableEquiv schedule times index ∈
          Set.Icc
            (definition75AtomLayerLowerTime layers tau
              (schedule.atomAt index))
            (definition75AtomLayerUpperTime layers tau
              (schedule.atomAt index))) ∧
      (∀ index : Fin M.atomCount, index.1 = 0 →
        tMin ≤
          definition75ScheduleRealTimesMeasurableEquiv schedule times index) ∧
      Monotone
        (definition75ScheduleRealTimesMeasurableEquiv schedule times) := by
  rw [mem_definition75ClosedScheduleTimeDomain_iff_scheduleCoordinates]
  constructor
  · rintro ⟨hband, hfirst, hadjacent⟩
    refine ⟨hband, hfirst, ?_⟩
    exact
      (definition75ClosedScheduleAdjacentTimes_iff_monotone schedule times).mp
        hadjacent
  · rintro ⟨hband, hfirst, hmonotone⟩
    refine ⟨hband, hfirst, ?_⟩
    exact
      (definition75ClosedScheduleAdjacentTimes_iff_monotone schedule times).mpr
        hmonotone

end RawIncidence

end

end Boltzmann.Molecule
