module

public import Boltzmann.Molecule.Definition73GrowingHistorySuffixFactorization

/-!
# Replacing one stored past clock commutes with the genuine future suffix

One ACTUAL already stored schedule position is chosen. Its signed real time
is replaced, while every original bottom and every ordered phase pair are
kept. The next actual local law reads only the existing phase projection,
so it is unchanged. Literal append commutes with replacement at castSucc;
induction through the existing changing-carrier suffix gives an exact
kernel image law at the SAME original past index, embedded with castLE.

Every future phase pair and time is untouched by the final map. The entire
future-history test remains arbitrary and the suffix's actual mass is kept,
including zero and infinite values. No Markovness, chronological acceptance,
past-contact preservation, independent clock distribution, or invariance of
the original past clock law is claimed. This is a covariance of the actual
future kernel, not an assertion that replacement preserves the full source.
All real radii, all dimensions and zero-length suffixes are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GrowingHistoryTimeCovariance

open Classical MeasureTheory ProbabilityTheory GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d count : ℕ}

/-- Replace precisely one already recorded signed time. Its ordered phase
pair and all original bottom coordinates stay literally unchanged. -/
def pastClockReplace (index : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73GrowingHistoryPrefix d M count :=
  (history.1, fun position =>
    ((history.2 position).1,
      if position = index then replacement else (history.2 position).2))

theorem measurable_pastClockReplace (index : Fin count) (replacement : ℝ) :
    Measurable (pastClockReplace (d := d) (M := M) index replacement) := by
  unfold pastClockReplace
  apply Measurable.prodMk measurable_fst
  apply Measurable.of_eval
  intro position
  by_cases same : position = index
  · simp only [ite_eq_left same]
    fun_prop
  · simp only [ite_eq_right same]
    fun_prop

/-- The replacement real parameter is itself jointly measurable with the
whole original history; it is not selected from a nonmeasurable fiber. -/
theorem measurable_pastClockReplace_joint (index : Fin count) :
    Measurable (fun point : ℝ × Definition73GrowingHistoryPrefix d M count =>
      pastClockReplace index point.1 point.2) := by
  unfold pastClockReplace
  apply Measurable.prodMk (measurable_fst.comp measurable_snd)
  apply Measurable.of_eval
  intro position
  by_cases same : position = index
  · simp only [ite_eq_left same]
    fun_prop
  · simp only [ite_eq_right same]
    fun_prop

theorem pastClockReplace_bottom (index : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    (pastClockReplace index replacement history).1 = history.1 := rfl

/-- Every stored ordered phase pair, including the replaced-clock entry,
is exactly the original pair. -/
theorem pastClockReplace_phasePair (index position : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    ((pastClockReplace index replacement history).2 position).1 =
      (history.2 position).1 := rfl

theorem pastClockReplace_clock (index : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    ((pastClockReplace index replacement history).2 index).2 = replacement := by
  simp [pastClockReplace]

/-- Any other recorded entry keeps both its phase pair AND signed time. -/
theorem pastClockReplace_output_of_ne (index position : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) (different : position ≠ index) :
    (pastClockReplace index replacement history).2 position = history.2 position := by
  simp only [pastClockReplace, ite_eq_right different]

/-- In the suffix's later carrier, the literal castLE of a past index
cannot alter any actual future entry, even its stored real event time. -/
theorem pastClockReplace_futureOutput (start remaining : ℕ) (index : Fin start)
    (replacement : ℝ) (history : Definition73GrowingHistoryPrefix d M (start + remaining))
    (position : Fin (start + remaining)) (future : start ≤ position.val) :
    (pastClockReplace (Fin.castLE (Nat.le_add_right start remaining) index)
      replacement history).2 position = history.2 position := by
  apply pastClockReplace_output_of_ne
  intro same
  have values : position.val = index.val := congrArg Fin.val same
  have past := index.isLt
  omega

/-- The next actual causal reader uses precisely this phase projection,
which does not change when a stored past time is replaced. -/
theorem pastClockReplace_phaseProjection (index : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    definition73GrowingHistoryPhaseProjection count (pastClockReplace index replacement history) =
      definition73GrowingHistoryPhaseProjection count history := rfl

/-- Literal Fin.snoc retains the new output and time while the same old
index becomes castSucc. No future coordinate is filled or discarded. -/
theorem pastClockReplace_append (index : Fin count) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    pastClockReplace index.castSucc replacement
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count (pastClockReplace index replacement history, output) := by
  apply Prod.ext
  · rfl
  · funext position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · simp only [pastClockReplace, definition73GrowingHistoryAppend, Fin.snoc_last,
        ite_eq_right (Fin.castSucc_ne_last index).symm]
    · simp only [pastClockReplace, definition73GrowingHistoryAppend, Fin.snoc_castSucc,
        Fin.castSucc_inj]

/-- At the literal newly appended slot, replacing a clock changes only
that output's signed time. This includes a zero-clock reference append,
without asserting that zero is an admissible collision time. -/
theorem pastClockReplace_append_last (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    pastClockReplace (Fin.last count) replacement
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count (history, (output.1, replacement)) := by
  apply Prod.ext
  · rfl
  · funext position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · simp [pastClockReplace, definition73GrowingHistoryAppend]
    · simp only [pastClockReplace, definition73GrowingHistoryAppend, Fin.snoc_castSucc,
        ite_eq_right (Fin.castSucc_ne_last earlier)]

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The genuine ordered incoming pair is unchanged, through its proved
original causal phase-only reader, not an independence hypothesis. -/
theorem actualIncoming_pastClockReplace (next : Fin M.atomCount)
    (index : Fin next.val) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M next.val) :
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations next
        (definition73GrowingHistoryPhaseProjection next.val
          (pastClockReplace index replacement history)) =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations next
        (definition73GrowingHistoryPhaseProjection next.val history) := rfl

/-- The EXISTING next local phase-time measure is identical: the changed
old clock is not an input to its actual phase-only factorization. -/
theorem growingHistoryLocalKernel_pastClockReplace (next : Fin M.atomCount) (epsilon : ℝ)
    (index : Fin next.val) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M next.val) :
    schedule.definition73GrowingHistoryLocalKernel hpath presentations next epsilon
        (pastClockReplace index replacement history) =
      schedule.definition73GrowingHistoryLocalKernel hpath presentations next epsilon history := by
  simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
    Kernel.comap_apply, pastClockReplace_phaseProjection]

/-- Actual changing-carrier step covariance preserves its full possibly
zero/infinite local mass; the new output law itself is not changed. -/
theorem growingHistoryStepKernel_pastClockReplace (next : Fin M.atomCount) (epsilon : ℝ)
    (index : Fin next.val) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M next.val) :
    schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon
        (pastClockReplace index replacement history) =
      (schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon history).map
        (pastClockReplace index.castSucc replacement) := by
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend next.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend next.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    schedule.definition73GrowingHistoryStepKernel_apply,
    growingHistoryLocalKernel_pastClockReplace schedule hpath presentations,
    Measure.map_map (measurable_pastClockReplace index.castSucc replacement) happend]
  apply congrArg (fun reader : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d M (next.val + 1) =>
    (schedule.definition73GrowingHistoryLocalKernel hpath presentations next epsilon history).map
      reader)
  funext output
  exact (pastClockReplace_append index replacement history output).symm

/-- Kernel-level form of the same genuine one-step covariance. -/
theorem growingHistoryStepKernel_comap_pastClockReplace
    (next : Fin M.atomCount) (epsilon : ℝ) (index : Fin next.val) (replacement : ℝ) :
    (schedule.definition73GrowingHistoryStepKernel (d := d) hpath presentations next epsilon).comap
        (pastClockReplace index replacement) (measurable_pastClockReplace index replacement) =
      (schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon).map
        (pastClockReplace index.castSucc replacement) := by
  apply Kernel.ext
  intro history
  rw [Kernel.comap_apply,
    Kernel.map_apply _ (measurable_pastClockReplace index.castSucc replacement)]
  exact growingHistoryStepKernel_pastClockReplace schedule hpath presentations next epsilon
    index replacement history

/-- The actual full suffix commutes with replacement of one stored PAST
clock, using its SAME original position embedded by castLE at the end.
All dependent future steps, outputs, times and killing mass are retained. -/
theorem growingHistorySuffixKernel_comap_pastClockReplace (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (index : Fin start) (replacement : ℝ) :
    (growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon
      start remaining hbound).comap
        (pastClockReplace index replacement) (measurable_pastClockReplace index replacement) =
      (growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound).map
        (pastClockReplace (Fin.castLE (Nat.le_add_right start remaining) index) replacement) := by
  revert hbound
  induction remaining with
  | zero =>
      intro hbound
      rw [growingHistorySuffixKernel_zero]
      apply Kernel.ext
      intro history
      erw [Kernel.comap_apply, Kernel.id_apply,
        Kernel.map_apply _ (measurable_pastClockReplace
          (Fin.castLE (Nat.le_add_right start 0) index) replacement),
        Kernel.id_apply, Measure.map_dirac' (measurable_pastClockReplace
          (Fin.castLE (Nat.le_add_right start 0) index) replacement)]
      rfl
  | succ remaining ih =>
      intro hbound
      let next : Fin M.atomCount := ⟨start + remaining, by omega⟩
      have hprevious : start + remaining ≤ M.atomCount := by omega
      let middleIndex : Fin (start + remaining) :=
        Fin.castLE (Nat.le_add_right start remaining) index
      have hindex : middleIndex.castSucc =
          Fin.castLE (Nat.le_add_right start (remaining + 1)) index := by
        apply Fin.ext
        rfl
      have step :
          (schedule.definition73GrowingHistoryStepKernel (d := d)
            hpath presentations next epsilon).comap
              (pastClockReplace middleIndex replacement)
              (measurable_pastClockReplace middleIndex replacement) =
            (schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon).map
              (pastClockReplace (Fin.castLE (Nat.le_add_right start (remaining + 1)) index)
                replacement) := by
        simpa only [hindex] using growingHistoryStepKernel_comap_pastClockReplace
          schedule hpath presentations next epsilon middleIndex replacement
      rw [growingHistorySuffixKernel_succ]
      calc
        _ = schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon ∘ₖ
            (growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
              hprevious).comap (pastClockReplace index replacement)
                (measurable_pastClockReplace index replacement) := by
          apply Kernel.ext
          intro history
          rfl
        _ = schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon ∘ₖ
            (growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
              hprevious).map (pastClockReplace middleIndex replacement) := by
          rw [ih hprevious]
        _ = (schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon).comap
              (pastClockReplace middleIndex replacement)
              (measurable_pastClockReplace middleIndex replacement) ∘ₖ
            growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
              hprevious := Kernel.comp_map _ _ (measurable_pastClockReplace middleIndex replacement)
        _ = (schedule.definition73GrowingHistoryStepKernel hpath presentations next epsilon).map
              (pastClockReplace (Fin.castLE (Nat.le_add_right start (remaining + 1)) index)
                replacement) ∘ₖ
            growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
              hprevious := by rw [step]
        _ = _ := (Kernel.map_comp _ _ _).symm

/-- EVERY earlier history has the exact transported suffix measure, not
merely equality after an outer native-volume integral. -/
theorem growingHistorySuffixKernel_pastClockReplace (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (index : Fin start) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M start) :
    growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound
        (pastClockReplace index replacement history) =
      (growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon
        start remaining hbound history).map
          (pastClockReplace (Fin.castLE (Nat.le_add_right start remaining) index) replacement) := by
  have same := congrArg
    (fun kernel : Kernel (Definition73GrowingHistoryPrefix d M start)
        (Definition73GrowingHistoryPrefix d M (start + remaining)) => kernel history)
    (growingHistorySuffixKernel_comap_pastClockReplace schedule hpath presentations epsilon
      start remaining hbound index replacement)
  rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pastClockReplace
    (Fin.castLE (Nat.le_add_right start remaining) index) replacement)] at same
  exact same

/-- SAME arbitrary measurable test of the complete later history. Any
dependence on the replaced old time is explicitly transported, not erased. -/
theorem lintegral_growingHistorySuffixKernel_pastClockReplace (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (index : Fin start) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M start)
    {Q : Definition73GrowingHistoryPrefix d M (start + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q later ∂growingHistorySuffixKernel schedule hpath presentations epsilon
      start remaining hbound (pastClockReplace index replacement history)) =
      ∫⁻ later, Q (pastClockReplace
        (Fin.castLE (Nat.le_add_right start remaining) index) replacement later)
        ∂growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
          hbound history := by
  rw [growingHistorySuffixKernel_pastClockReplace schedule hpath presentations epsilon,
    lintegral_map hQ (measurable_pastClockReplace
      (Fin.castLE (Nat.le_add_right start remaining) index) replacement)]

/-- The ACTUAL suffix mass is unchanged by this past-clock replacement;
the common mass is not asserted to be one, finite or nonzero. -/
theorem growingHistorySuffixKernel_mass_pastClockReplace (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (index : Fin start) (replacement : ℝ)
    (history : Definition73GrowingHistoryPrefix d M start) :
    growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound
        (pastClockReplace index replacement history) Set.univ =
      growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon start remaining
        hbound history Set.univ := by
  rw [growingHistorySuffixKernel_pastClockReplace schedule hpath presentations epsilon,
    Measure.map_apply (measurable_pastClockReplace
      (Fin.castLE (Nat.le_add_right start remaining) index) replacement) MeasurableSet.univ]
  rfl

end

end Boltzmann.Molecule.GrowingHistoryTimeCovariance
