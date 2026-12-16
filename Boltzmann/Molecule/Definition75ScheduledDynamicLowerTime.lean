module

public import Boltzmann.Molecule.Definition73FixedStateMutation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: the scheduled dynamic lower time

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof parts 2--3,
especially equations (7.13)--(7.15), printed pages 65--67.  The induction
removes the smallest atom in a total descendant-before-ancestor order and
reuses that atom's event time as the lower endpoint for the remaining
molecule.  On the present fixed ambient carrier, this means that schedule
index zero reads the original auxiliary `tMin`, while every positive index
reads the stored time of its immediate schedule predecessor.

The same rule is retained both within one layer and across a layer boundary:
the next atom's own layer interval is imposed separately by the windowed
kernel, so this lower endpoint is never reset to the next layer boundary.
The pointwise mutation laws below prove that processing the current atom
makes its output time exactly the lower endpoint read by the next atom.  They
use only exact coordinate readback, never a conclusion extracted from an
aggregate measure identity.

This module does not update the paper's auxiliary `ellMin`.  After a genuine
deletion that parameter must become the removed atom's layer, and its
lower-layer quantifier must range only over the retained suffix.  The current
repository has no exact deletion/reindexing equivalence identifying that
suffix with a reduced molecule carrier.  No window kernel, scheduled
composition, support theorem, strict/closed endpoint replacement, equation
(7.13), equation (7.15), or Proposition 7.5 is asserted here.
-/

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace RawIncidence

open Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-! ## The immediate predecessor on the fixed ambient schedule -/

/-- The immediate preceding position in the same ambient finite schedule.
The first position has no predecessor; every positive position is sent to
the position whose natural value is one smaller. -/
def definition75ScheduledPreviousIndex
    (index : Fin M.atomCount) : Option (Fin M.atomCount) :=
  if hzero : index.1 = 0 then
    none
  else
    some ⟨index.1 - 1, by omega⟩

/-- A schedule position has no immediate predecessor exactly when it is the
first position. -/
@[simp]
theorem definition75ScheduledPreviousIndex_eq_none_iff
    (index : Fin M.atomCount) :
    definition75ScheduledPreviousIndex index = none ↔ index.1 = 0 := by
  by_cases hzero : index.1 = 0
  · simp [definition75ScheduledPreviousIndex, hzero]
  · simp [definition75ScheduledPreviousIndex, hzero]

/-- Exact value characterization of the immediate predecessor.  Retaining
the `Option` equality makes the representation usable without choosing a
spurious predecessor at index zero. -/
theorem definition75ScheduledPreviousIndex_eq_some_iff
    (index previous : Fin M.atomCount) :
    definition75ScheduledPreviousIndex index = some previous ↔
      index.1 ≠ 0 ∧ previous.1 + 1 = index.1 := by
  by_cases hzero : index.1 = 0
  · simp [definition75ScheduledPreviousIndex, hzero]
  · constructor
    · intro hprevious
      have heq :
          (⟨index.1 - 1, by omega⟩ : Fin M.atomCount) = previous := by
        simpa [definition75ScheduledPreviousIndex, hzero] using hprevious
      refine ⟨hzero, ?_⟩
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · rintro ⟨_, hvalue⟩
      rw [definition75ScheduledPreviousIndex, dite_eq_right hzero]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Reading a predecessor equality exposes its exact natural-coordinate
relation. -/
theorem definition75ScheduledPreviousIndex_val
    {index previous : Fin M.atomCount}
    (hprevious :
      definition75ScheduledPreviousIndex index = some previous) :
    previous.1 + 1 = index.1 :=
  (definition75ScheduledPreviousIndex_eq_some_iff index previous).mp
    hprevious |>.2

/-- Conversely, two consecutive positions are related by the predecessor
function. -/
theorem definition75ScheduledPreviousIndex_eq_some_of_consecutive
    {index previous : Fin M.atomCount}
    (hconsecutive : previous.1 + 1 = index.1) :
    definition75ScheduledPreviousIndex index = some previous := by
  rw [definition75ScheduledPreviousIndex_eq_some_iff]
  exact ⟨by omega, hconsecutive⟩

/-- An immediate predecessor is strictly earlier in the ambient schedule. -/
theorem definition75ScheduledPreviousIndex_lt
    {index previous : Fin M.atomCount}
    (hprevious :
      definition75ScheduledPreviousIndex index = some previous) :
    previous < index := by
  have hvalue := definition75ScheduledPreviousIndex_val hprevious
  change previous.1 < index.1
  omega

/-! ## The state-dependent lower endpoint -/

/-- Lower endpoint used when processing one schedule position.  Index zero
uses the original induction parameter.  A positive index uses the event time
already stored at its immediate predecessor atom. -/
def definition75ScheduledDynamicLowerTime {d : ℕ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) : ℝ :=
  match definition75ScheduledPreviousIndex index with
  | none => tMin
  | some previous => state.2 (schedule.atomAt previous)

/-- At the first schedule position, the dynamic lower endpoint is exactly
the original auxiliary lower time. -/
theorem definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
    {d : ℕ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (hzero : index.1 = 0) :
    definition75ScheduledDynamicLowerTime schedule tMin index state =
      tMin := by
  rw [definition75ScheduledDynamicLowerTime]
  simp [definition75ScheduledPreviousIndex, hzero]

/-- At every positive position, the dynamic lower endpoint is exactly the
stored time of the represented immediate predecessor. -/
theorem definition75ScheduledDynamicLowerTime_eq_previousTime
    {d : ℕ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (index previous : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (hprevious :
      definition75ScheduledPreviousIndex index = some previous) :
    definition75ScheduledDynamicLowerTime schedule tMin index state =
      state.2 (schedule.atomAt previous) := by
  rw [definition75ScheduledDynamicLowerTime, hprevious]

/-- Consecutive-index form of the previous-time expansion. -/
theorem definition75ScheduledDynamicLowerTime_eq_previousTime_of_consecutive
    {d : ℕ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (index previous : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (hconsecutive : previous.1 + 1 = index.1) :
    definition75ScheduledDynamicLowerTime schedule tMin index state =
      state.2 (schedule.atomAt previous) := by
  exact definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
    index previous state
      (definition75ScheduledPreviousIndex_eq_some_of_consecutive
        hconsecutive)

/-- The lower endpoint at a fixed schedule position is measurable in the
exact fixed phase--time state. -/
theorem measurable_definition75ScheduledDynamicLowerTime {d : ℕ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (index : Fin M.atomCount) :
    Measurable
      (definition75ScheduledDynamicLowerTime
        (d := d) (zFixed := zFixed) schedule tMin index) := by
  unfold definition75ScheduledDynamicLowerTime
  cases hprevious : definition75ScheduledPreviousIndex index with
  | none =>
      exact measurable_const
  | some previous =>
      exact (measurable_pi_apply (schedule.atomAt previous)).comp
        measurable_snd

/-! ## Pointwise compatibility with exact state mutation -/

/-- Processing an atom preserves the lower endpoint used for that same atom.
At index zero the endpoint is constant.  At a positive index the endpoint is
read from a strictly earlier, hence distinct, atom coordinate and is preserved
by exact unequal-coordinate readback. -/
theorem definition75ScheduledDynamicLowerTime_update_current
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :
    definition75ScheduledDynamicLowerTime schedule tMin index
        ((presentations (schedule.atomAt index))
          |>.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output)) =
      definition75ScheduledDynamicLowerTime schedule tMin index state := by
  cases hprevious : definition75ScheduledPreviousIndex index with
  | none =>
      have hzero : index.1 = 0 :=
        (definition75ScheduledPreviousIndex_eq_none_iff index).mp hprevious
      rw [definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
          schedule tMin index _ hzero,
        definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero
          schedule tMin index state hzero]
  | some previous =>
      rw [definition75ScheduledDynamicLowerTime_eq_previousTime schedule
          tMin index previous _ hprevious,
        definition75ScheduledDynamicLowerTime_eq_previousTime schedule
          tMin index previous state hprevious]
      have hne :
          schedule.atomAt previous ≠ schedule.atomAt index := by
        intro heq
        exact (definition75ScheduledPreviousIndex_lt hprevious).ne
          (schedule.atomAt.injective heq)
      exact
        (presentations (schedule.atomAt index))
          |>.definition73UpdateFixedPhaseTimeState_time_of_ne hpath zFixed
            (state, output) hne

/-- The central recursive identity: after the current atom is mutated, the
dynamic lower endpoint read by its immediate successor is exactly the current
compatible output time. -/
theorem definition75ScheduledDynamicLowerTime_next_update_eq_outputTime
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (current next : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt current)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed)
    (hprevious :
      definition75ScheduledPreviousIndex next = some current) :
    definition75ScheduledDynamicLowerTime schedule tMin next
        ((presentations (schedule.atomAt current))
          |>.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output)) =
      output.1.2 := by
  rw [definition75ScheduledDynamicLowerTime_eq_previousTime schedule tMin
      next current _ hprevious]
  exact
    (presentations (schedule.atomAt current))
      |>.definition73UpdateFixedPhaseTimeState_time_self hpath zFixed
        (state, output)

/-- Natural-coordinate version of the same recursive identity. -/
theorem definition75ScheduledDynamicLowerTime_next_update_eq_outputTime_of_consecutive
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (current next : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output :
      (presentations (schedule.atomAt current)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed)
    (hconsecutive : current.1 + 1 = next.1) :
    definition75ScheduledDynamicLowerTime schedule tMin next
        ((presentations (schedule.atomAt current))
          |>.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output)) =
      output.1.2 := by
  exact
    definition75ScheduledDynamicLowerTime_next_update_eq_outputTime
      presentations hpath schedule tMin zFixed current next state output
        (definition75ScheduledPreviousIndex_eq_some_of_consecutive
          hconsecutive)

end RawIncidence

end

end Boltzmann.Molecule
