module

public import Boltzmann.Molecule.Definition75WindowedAtomStateSupport
public import Boltzmann.Molecule.Definition75WindowedScheduledStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: the literal window invariant of a schedule prefix

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  For a fixed atom schedule and a bounded prefix length,
this production module records the exact set of fixed phase--time states
whose stored time at every already processed atom belongs to that atom's own literal
closed induction window.

The successor theorem separates this invariant into the old prefix condition
and the newly processed atom condition.  The deterministic update theorem
then proves the corresponding pointwise preservation fact: the current atom
reads back the supplied compatible output time, while every earlier schedule
atom keeps its old stored time.  The latter step uses injectivity of
`schedule.atomAt` and the exact `time_of_ne` readback theorem; no termwise fact
is inferred from an aggregate support statement.

The lower endpoint `tMin` is fixed throughout this module.  No kernel-support
claim is made here, and there is no physical-event selector, dynamic lower
endpoint, atom deletion or reindexing, normalization, Markov property,
schedule independence, equation (7.15), or Proposition 7.5 conclusion.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

open Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-! ## Exact stored-time invariant of a bounded schedule prefix -/

/-- States whose stored time at each schedule position strictly before
`count` lies in that position's atom-dependent literal closed induction
window.  The `Fin (atomCount + 1)` bound includes both the empty and full
prefixes. -/
def definition75WindowedScheduledFixedStatePrefixSet {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  ⋂ index : Fin M.atomCount,
    if index.1 < count.1 then
      definition75StoredAtomTimeWindowSet layers tau
        (schedule.atomAt index) tMin zFixed
    else
      univ

/-- Membership is the exact pointwise condition at every schedule position
strictly before the prefix bound. -/
theorem mem_definition75WindowedScheduledFixedStatePrefixSet_iff {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {count : Fin (M.atomCount + 1)}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75WindowedScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed count ↔
      ∀ index : Fin M.atomCount, index.1 < count.1 →
        state.2 (schedule.atomAt index) ∈
          definition75ClosedInductionTimeWindow layers tau
            (schedule.atomAt index) tMin := by
  simp [definition75WindowedScheduledFixedStatePrefixSet,
    definition75StoredAtomTimeWindowSet]

/-- The empty schedule prefix imposes no stored-time restriction. -/
@[simp]
theorem definition75WindowedScheduledFixedStatePrefixSet_zero {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed (0 : Fin (M.atomCount + 1)) = univ := by
  ext state
  simp [mem_definition75WindowedScheduledFixedStatePrefixSet_iff]

/-- Exact successor membership: preserve every earlier schedule condition
and add precisely the literal stored-time window for the atom at `index`. -/
theorem mem_definition75WindowedScheduledFixedStatePrefixSet_succ_iff
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    state ∈ definition75WindowedScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed index.succ ↔
      state ∈ definition75WindowedScheduledFixedStatePrefixSet schedule
          layers tau tMin zFixed index.castSucc ∧
        state ∈ definition75StoredAtomTimeWindowSet layers tau
          (schedule.atomAt index) tMin zFixed := by
  rw [mem_definition75WindowedScheduledFixedStatePrefixSet_iff,
    mem_definition75WindowedScheduledFixedStatePrefixSet_iff,
    mem_definition75StoredAtomTimeWindowSet_iff]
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

/-- Set-level successor decomposition corresponding to the exact membership
formula above. -/
theorem definition75WindowedScheduledFixedStatePrefixSet_succ {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.succ =
      definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.castSucc ∩
        definition75StoredAtomTimeWindowSet layers tau
          (schedule.atomAt index) tMin zFixed := by
  ext state
  exact mem_definition75WindowedScheduledFixedStatePrefixSet_succ_iff
    schedule layers tau tMin zFixed index state

/-- Every bounded prefix invariant is measurable.  This proof retains the
literal finite intersection over schedule indices and the measurable
closed-window set at each active index. -/
theorem measurableSet_definition75WindowedScheduledFixedStatePrefixSet
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    MeasurableSet
      (definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed count) := by
  unfold definition75WindowedScheduledFixedStatePrefixSet
  apply MeasurableSet.iInter
  intro index
  by_cases hindex : index.1 < count.1
  · rw [ite_eq_left hindex]
    exact measurableSet_definition75StoredAtomTimeWindowSet layers tau
      (schedule.atomAt index) tMin zFixed
  · rw [ite_eq_right hindex]
    exact MeasurableSet.univ

/-! ## Pointwise preservation by the next exact fixed-state mutation -/

/-- Exact mutation preimage of the successor invariant.  The forward and
reverse directions both use unequal-atom readback for the old prefix, while
the current coordinate is exactly the compatible output's time. -/
theorem definition73UpdateFixedPhaseTimeState_mem_windowedScheduledPrefix_succ_iff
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
        definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.succ ↔
      state ∈ definition75WindowedScheduledFixedStatePrefixSet schedule
          layers tau tMin zFixed index.castSucc ∧
        output.1.2 ∈ definition75ClosedInductionTimeWindow layers tau
          (schedule.atomAt index) tMin := by
  rw [mem_definition75WindowedScheduledFixedStatePrefixSet_succ_iff]
  have hne_of_lt (earlier : Fin M.atomCount)
      (hearlier : earlier.1 < index.1) :
      schedule.atomAt earlier ≠ schedule.atomAt index := by
    intro heq
    have hindex : earlier = index := schedule.atomAt.injective heq
    subst earlier
    exact (Nat.lt_irrefl index.1) hearlier
  constructor
  · rintro ⟨hupdated, hcurrent⟩
    constructor
    · rw [mem_definition75WindowedScheduledFixedStatePrefixSet_iff] at hupdated ⊢
      intro earlier hearlier
      rw [← (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState_time_of_ne
        hpath zFixed
          (state, output) (hne_of_lt earlier hearlier)]
      exact hupdated earlier hearlier
    · rw [mem_definition75StoredAtomTimeWindowSet_iff] at hcurrent
      rw [(presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState_time_self
        hpath zFixed (state, output)] at hcurrent
      exact hcurrent
  · rintro ⟨hstate, houtput⟩
    constructor
    · rw [mem_definition75WindowedScheduledFixedStatePrefixSet_iff] at hstate ⊢
      intro earlier hearlier
      rw [(presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState_time_of_ne
        hpath zFixed (state, output) (hne_of_lt earlier hearlier)]
      exact hstate earlier hearlier
    · rw [mem_definition75StoredAtomTimeWindowSet_iff]
      rw [(presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState_time_self
        hpath zFixed (state, output)]
      exact houtput

/-- Updating the atom at `index` carries the old prefix invariant into the
successor invariant whenever the supplied compatible output time belongs to
that atom's literal closed window.  Earlier atom times are transported only
through the exact unequal-atom readback theorem. -/
theorem definition73UpdateFixedPhaseTimeState_mem_windowedScheduledPrefix_succ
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
        zFixed)
    (hstate :
      state ∈ definition75WindowedScheduledFixedStatePrefixSet schedule
        layers tau tMin zFixed index.castSucc)
    (houtput : output.1.2 ∈
      definition75ClosedInductionTimeWindow layers tau
        (schedule.atomAt index) tMin) :
    (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
        hpath zFixed (state, output) ∈
      definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.succ := by
  exact
    (definition73UpdateFixedPhaseTimeState_mem_windowedScheduledPrefix_succ_iff
      presentations hpath schedule layers tau tMin zFixed index state
        output).2 ⟨hstate, houtput⟩

end RawIncidence

end

end Boltzmann.Molecule
