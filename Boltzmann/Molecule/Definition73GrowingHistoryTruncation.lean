module

public import Boltzmann.Molecule.Definition73GrowingHistoryCoordinates

/-!
# Literal truncation of actual growing output histories

Locked source: arXiv:2408.07818v3, Definition 7.3 and Remark 7.4(1),
printed pages 64--65. Truncation retains ALL original bottom phases and
the complete phase/time output at each earlier schedule position. It is
the actual finite-index restriction, not a new phase-only carrier or a
chosen completion. Empty prefixes, empty atom carriers and equal counts
are retained.

Appending an arbitrary full local output leaves every already recorded
prefix unchanged. The exact bridge to the existing full-Atom-history
projection retains the literal original schedule indices. These are
measurable coordinate identities only: no equality of future and stopped
kernel measures, normalization or input alignment is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

variable {M : RawIncidence} {d count total : ℕ}

/-- Keep every original bottom phase and exactly the earlier full outputs. -/
def definition73GrowingHistoryTruncation (hle : count ≤ total)
    (history : Definition73GrowingHistoryPrefix d M total) :
    Definition73GrowingHistoryPrefix d M count :=
  (history.1, fun earlier ↦
    history.2 ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt hle⟩)

/-- Actual finite-index truncation is measurable, including an empty prefix. -/
theorem measurable_definition73GrowingHistoryTruncation (hle : count ≤ total) :
    Measurable (definition73GrowingHistoryTruncation (d := d) (M := M) hle) := by
  unfold definition73GrowingHistoryTruncation
  fun_prop

/-- Truncating to the same count is the identity on the ENTIRE history. -/
theorem definition73GrowingHistoryTruncation_self (count : ℕ) :
    definition73GrowingHistoryTruncation (d := d) (M := M) (Nat.le_refl count) = id := by
  funext history
  apply Prod.ext
  · rfl
  · funext earlier
    rfl

/-- A new arbitrary phase/time output cannot alter any earlier stored prefix. -/
theorem definition73GrowingHistoryTruncation_append (hle : count ≤ total)
    (history : Definition73GrowingHistoryPrefix d M total)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73GrowingHistoryTruncation (Nat.le_trans hle (Nat.le_succ total))
        (definition73GrowingHistoryAppend total (history, output)) =
      definition73GrowingHistoryTruncation hle history := by
  apply Prod.ext
  · rfl
  · funext earlier
    let oldIndex : Fin total := ⟨earlier.val, Nat.lt_of_lt_of_le earlier.isLt hle⟩
    change Fin.snoc (α := fun _ ↦ Definition73LocalPhaseTimeOutput d)
      history.2 output oldIndex.castSucc = history.2 oldIndex
    exact Fin.snoc_castSucc (α := fun _ ↦ Definition73LocalPhaseTimeOutput d)
      output history.2 oldIndex

/-- Truncation of the actual larger full-history projection is exactly the
existing smaller projection, with the same original atom identities. -/
theorem definition73GrowingHistoryTruncation_prefixProjection
    (schedule : M.Definition73AtomLinearization) (hle : count ≤ total)
    (htotal : total ≤ M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    definition73GrowingHistoryTruncation hle
        (schedule.definition73GrowingHistoryPrefixProjection htotal history) =
      schedule.definition73GrowingHistoryPrefixProjection (Nat.le_trans hle htotal) history := rfl

end Boltzmann.Molecule
