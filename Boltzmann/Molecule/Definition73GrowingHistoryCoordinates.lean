module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryUpdate
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Growing prefixes of actual ordered atom outputs and times

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
construction in Proposition 7.5, printed pages 64--67. The growing carrier
retains all actual bottom phases and the complete local output, consisting
of an ordered outgoing phase pair and its event time, at every visited
schedule index. Restriction is defined at every count up to and including
the full atom count. No unvisited output or time is filled by a default.

Appending an actual local output is literally `Fin.snoc`. The actual
single-entry history update, and hence the original shared-edge/time update,
commutes with this append after restricting to the next visited prefix.
At the full count an exact measurable equivalence reconstructs the entire
atom history, including every stored time and the empty-atom case.

The separate phase-only projection is available to causal local input
readers, but it is not used to discard times from the growing output
carrier. This module constructs no kernel, distribution product, time
restriction, physical indicator, or ambient/singular measure identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- Every actual bottom phase and the complete ordered local output/time
at each already visited schedule index. -/
abbrev Definition73GrowingHistoryPrefix (d : ℕ) (M : RawIncidence) (count : ℕ) :=
  Definition73BottomEndPhaseConfiguration d M ×
    (Fin count → Definition73LocalPhaseTimeOutput d)

variable {M : RawIncidence} {d : ℕ}

/-- Append one full local output, including its time, without changing any
bottom phase or previously recorded output. -/
def definition73GrowingHistoryAppend (count : ℕ)
    (pair : Definition73GrowingHistoryPrefix d M count ×
      Definition73LocalPhaseTimeOutput d) :
    Definition73GrowingHistoryPrefix d M (count + 1) :=
  (pair.1.1, Fin.snoc pair.1.2 pair.2)

/-- Literal finite-output append is jointly measurable. -/
theorem measurable_definition73GrowingHistoryAppend (count : ℕ) :
    Measurable (definition73GrowingHistoryAppend (d := d) (M := M) count) := by
  unfold definition73GrowingHistoryAppend
  apply Measurable.prodMk
  · fun_prop
  · apply measurable_pi_lambda
    intro coordinate
    cases coordinate using Fin.lastCases
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop

/-- The phase-only view used by a causal incoming reader. The original
growing carrier still records every time; this is only a separate projection. -/
def definition73GrowingHistoryPhaseProjection (count : ℕ)
    (earlierData : Definition73GrowingHistoryPrefix d M count) :
    Definition73BottomEndPhaseConfiguration d M ×
      (Fin count → PhasePoint d × PhasePoint d) :=
  (earlierData.1, fun earlier ↦ (earlierData.2 earlier).1)

/-- The input-reader view is an actual measurable coordinate projection. -/
theorem measurable_definition73GrowingHistoryPhaseProjection (count : ℕ) :
    Measurable (definition73GrowingHistoryPhaseProjection (d := d) (M := M) count) := by
  unfold definition73GrowingHistoryPhaseProjection
  fun_prop

namespace RawIncidence.Definition73AtomLinearization

/-- Restrict the actual full atom-output history to the first `count`
schedule positions. The weak upper bound includes the terminal count. -/
def definition73GrowingHistoryPrefixProjection
    (schedule : M.Definition73AtomLinearization) {count : ℕ}
    (hcount : count ≤ M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    Definition73GrowingHistoryPrefix d M count :=
  (history.1, fun earlier ↦
    history.2 (schedule.atomAt ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt hcount⟩))

/-- Every bounded full-output prefix is a measurable coordinate restriction. -/
theorem measurable_definition73GrowingHistoryPrefixProjection
    (schedule : M.Definition73AtomLinearization) {count : ℕ}
    (hcount : count ≤ M.atomCount) :
    Measurable (schedule.definition73GrowingHistoryPrefixProjection (d := d) hcount) := by
  unfold definition73GrowingHistoryPrefixProjection
  fun_prop

/-- Updating the next actual atom and taking the next prefix is exactly
appending that atom's complete output to the earlier prefix. -/
theorem definition73GrowingHistoryPrefixProjection_historyUpdate
    (schedule : M.Definition73AtomLinearization) (index : Fin M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d))
    (localOutput : Definition73LocalPhaseTimeOutput d) :
    schedule.definition73GrowingHistoryPrefixProjection
        (Nat.succ_le_of_lt index.isLt)
        (history.1, Function.update history.2 (schedule.atomAt index) localOutput) =
      definition73GrowingHistoryAppend index.val
        (schedule.definition73GrowingHistoryPrefixProjection
          (Nat.le_of_lt index.isLt) history, localOutput) := by
  apply Prod.ext
  · rfl
  · funext coordinate
    refine Fin.lastCases ?_ (fun earlier ↦ ?_) coordinate
    · change Function.update history.2 (schedule.atomAt index) localOutput
          (schedule.atomAt index) =
        Fin.snoc (α := fun _ ↦ Definition73LocalPhaseTimeOutput d)
          (schedule.definition73GrowingHistoryPrefixProjection
            (Nat.le_of_lt index.isLt) history).2 localOutput (Fin.last index.val)
      simp only [Function.update_self, Fin.snoc_last]
    · let earlierIndex : Fin M.atomCount :=
        ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩
      have hne : schedule.atomAt earlierIndex ≠ schedule.atomAt index := by
        intro hsame
        have hval := congrArg Fin.val (schedule.atomAt.injective hsame)
        have hbefore : earlierIndex.val < index.val := earlier.isLt
        omega
      change Function.update history.2 (schedule.atomAt index) localOutput
          (schedule.atomAt earlierIndex) =
        Fin.snoc (α := fun _ ↦ Definition73LocalPhaseTimeOutput d)
          (schedule.definition73GrowingHistoryPrefixProjection
            (Nat.le_of_lt index.isLt) history).2 localOutput earlier.castSucc
      rw [Fin.snoc_castSucc, Function.update_of_ne hne]
      rfl

/-- The same append square for the original actual shared-edge and atom-time
update, through its already proved exact history chart. -/
theorem definition73GrowingHistoryPrefixProjection_stateUpdate
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : Definition73LocalPhaseTimeOutput d) :
    schedule.definition73GrowingHistoryPrefixProjection
        (Nat.succ_le_of_lt index.isLt)
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          ((presentations (schedule.atomAt index)).updateAllEdgePhaseTimeState
            state localOutput)) =
      definition73GrowingHistoryAppend index.val
        (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_of_lt index.isLt)
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state),
          localOutput) := by
  rw [definition73AtomOutputHistoryMeasurableEquiv_update]
  exact schedule.definition73GrowingHistoryPrefixProjection_historyUpdate index _ localOutput

/-- At the complete count the prefix is precisely the full history,
reindexed by the actual atom schedule. No output or time has been forgotten. -/
def definition73GrowingHistoryTerminalMeasurableEquiv
    (schedule : M.Definition73AtomLinearization) :
    (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) ≃ᵐ
        Definition73GrowingHistoryPrefix d M M.atomCount where
  toEquiv :=
    { toFun := schedule.definition73GrowingHistoryPrefixProjection (Nat.le_refl _)
      invFun := fun earlierData ↦
        (earlierData.1, fun atom ↦ earlierData.2 (schedule.indexOf atom))
      left_inv := by
        intro history
        apply Prod.ext
        · rfl
        · funext atom
          exact congrArg history.2 (schedule.atomAt_indexOf atom)
      right_inv := by
        intro earlierData
        apply Prod.ext
        · rfl
        · funext index
          exact congrArg earlierData.2 (schedule.indexOf_atomAt index) }
  measurable_toFun :=
    schedule.measurable_definition73GrowingHistoryPrefixProjection (Nat.le_refl _)
  measurable_invFun := by
    change Measurable (fun earlierData : Definition73GrowingHistoryPrefix d M M.atomCount ↦
      (earlierData.1, fun atom ↦ earlierData.2 (schedule.indexOf atom)))
    fun_prop

/-- The terminal chart is the same literal weakly bounded restriction. -/
theorem definition73GrowingHistoryTerminalMeasurableEquiv_apply
    (schedule : M.Definition73AtomLinearization)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv history =
      schedule.definition73GrowingHistoryPrefixProjection (Nat.le_refl _) history := rfl

/-- The inverse terminal chart reads each full output/time at its actual
schedule index and retains the supplied bottom block. -/
theorem definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply
    (schedule : M.Definition73AtomLinearization)
    (earlierData : Definition73GrowingHistoryPrefix d M M.atomCount) :
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm earlierData =
      (earlierData.1, fun atom ↦ earlierData.2 (schedule.indexOf atom)) := rfl

/-- Reconstruction from the terminal prefix recovers the whole original
history, including all atom times and the empty-atom case. -/
theorem definition73GrowingHistoryTerminalMeasurableEquiv_reconstruct
    (schedule : M.Definition73AtomLinearization)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (schedule.definition73GrowingHistoryPrefixProjection (Nat.le_refl _) history) =
      history :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply history

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
