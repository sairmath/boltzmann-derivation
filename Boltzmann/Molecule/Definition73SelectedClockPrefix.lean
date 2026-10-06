module

public import Boltzmann.Molecule.Definition73SelectedClockRestoration
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73CausalHistoryIncoming

/-!
# Literal selected-clock prefix indices and actual historical incoming pairs

A global selected set consists of original schedule indices, counted once.
Its bounded prefix is the exact Fin.castLE preimage, not a new enumeration.
On appending an atom it is the old selected castSucc image, with the literal
new last position inserted exactly when that original atom is selected.

The historical incoming reader uses the existing causal input at that
original schedule position, after literal truncation of the complete
growing history. All original bottom phases and earlier output labels
remain. Any appended output leaves old incoming pairs unchanged; at the
new last position the reader is the actual incoming pair of the preceding
history. Restoring selected times changes none of these pairs. These are
pointwise coordinate identities, not assumptions about source measures,
clock independence, physical acceptance or Markov normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SelectedClockPrefix

open Classical MeasureTheory SelectedClockRestoration

noncomputable section

variable {M : RawIncidence} {d count : ℕ}

/-- Exact bounded preimage of the selected ORIGINAL schedule indices. -/
def selectedBefore (selected : Finset (Fin M.atomCount)) (count : ℕ)
    (bound : count ≤ M.atomCount) : Finset (Fin count) :=
  Finset.univ.filter (fun position : Fin count => Fin.castLE bound position ∈ selected)

theorem mem_selectedBefore (selected : Finset (Fin M.atomCount))
    (bound : count ≤ M.atomCount) (position : Fin count) :
    position ∈ selectedBefore selected count bound ↔ Fin.castLE bound position ∈ selected := by
  simp only [selectedBefore, Finset.mem_filter, Finset.mem_univ, true_and]

theorem selectedBefore_zero (selected : Finset (Fin M.atomCount))
    (bound : 0 ≤ M.atomCount) :
    selectedBefore selected 0 bound = ∅ := by
  apply Finset.ext
  intro position
  exact Fin.elim0 position

/-- Old prefix positions retain exactly the SAME global selected status. -/
theorem mem_selectedBefore_castSucc (selected : Finset (Fin M.atomCount))
    (bound : count + 1 ≤ M.atomCount) (position : Fin count) :
    position.castSucc ∈ selectedBefore selected (count + 1) bound ↔
      position ∈ selectedBefore selected count
        (Nat.le_trans (Nat.le_succ count) bound) := by
  exact (mem_selectedBefore selected bound position.castSucc).trans
    (mem_selectedBefore selected (Nat.le_trans (Nat.le_succ count) bound) position).symm

/-- The new last index is precisely the original next scheduled atom. -/
theorem mem_selectedBefore_last (selected : Finset (Fin M.atomCount))
    (bound : count + 1 ≤ M.atomCount) :
    Fin.last count ∈ selectedBefore selected (count + 1) bound ↔
      (⟨count, by omega⟩ : Fin M.atomCount) ∈ selected := by
  exact mem_selectedBefore selected bound (Fin.last count)

/-- Successor decomposition on literal Fin indices, retaining empty or
full selections without replacing their subtype carriers. -/
theorem selectedBefore_succ (selected : Finset (Fin M.atomCount))
    (bound : count + 1 ≤ M.atomCount) :
    selectedBefore selected (count + 1) bound =
      if (⟨count, by omega⟩ : Fin M.atomCount) ∈ selected then
        insert (Fin.last count) (selectedSucc (selectedBefore selected count
          (Nat.le_trans (Nat.le_succ count) bound)))
      else selectedSucc (selectedBefore selected count
        (Nat.le_trans (Nat.le_succ count) bound)) := by
  split_ifs with nextSelected
  · apply Finset.ext
    intro position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · exact iff_of_true ((mem_selectedBefore_last selected bound).2 nextSelected)
        (Finset.mem_insert_self _ _)
    · simp only [mem_selectedBefore_castSucc, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, mem_selectedSucc_castSucc]
  · apply Finset.ext
    intro position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · exact iff_of_false (fun h => nextSelected ((mem_selectedBefore_last selected bound).1 h))
        (not_mem_selectedSucc_last _)
    · exact (mem_selectedBefore_castSucc selected bound earlier).trans
        (mem_selectedSucc_castSucc _ earlier).symm

/-- All selected-clock restoration preserves every truncated phase-only
prefix, while the complete growing history still keeps its signed clocks. -/
theorem phaseProjection_truncation_restoreClocks {total : ℕ} (hle : count ≤ total)
    (selection : Finset (Fin total)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M total) :
    definition73GrowingHistoryPhaseProjection count
        (definition73GrowingHistoryTruncation hle (restoreClocks selection clocks history)) =
      definition73GrowingHistoryPhaseProjection count
        (definition73GrowingHistoryTruncation hle history) := rfl

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The TRUE historical incoming pair at an original schedule index,
read from literal bottom/earlier output data, with no future completion. -/
def pastIncoming (bound : count ≤ M.atomCount) (position : Fin count)
    (history : Definition73GrowingHistoryPrefix d M count) : PhasePoint d × PhasePoint d :=
  schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
    (Fin.castLE bound position)
    (definition73GrowingHistoryPhaseProjection position.val
      (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history))

theorem measurable_pastIncoming (bound : count ≤ M.atomCount) (position : Fin count) :
    Measurable (pastIncoming (d := d) schedule hpath presentations bound position) :=
  (schedule.measurable_definition73CausalHistoryIncomingPhasePair hpath presentations
    (Fin.castLE bound position)).comp
      ((measurable_definition73GrowingHistoryPhaseProjection position.val).comp
        (measurable_definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt)))

/-- ANY full local output appended later leaves an old actual incoming
pair unchanged, retaining its original global schedule identity. -/
theorem pastIncoming_append_castSucc (bound : count + 1 ≤ M.atomCount)
    (position : Fin count) (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    pastIncoming schedule hpath presentations bound position.castSucc
        (definition73GrowingHistoryAppend count (history, output)) =
      pastIncoming schedule hpath presentations
        (Nat.le_trans (Nat.le_succ count) bound) position history := by
  exact congrArg (fun earlier : Definition73GrowingHistoryPrefix d M position.val =>
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
      (Fin.castLE bound position.castSucc)
      (definition73GrowingHistoryPhaseProjection position.val earlier))
    (definition73GrowingHistoryTruncation_append
      (Nat.le_of_lt position.isLt) history output)

/-- At the newly appended position, the historical reader is the actual
next atom's input from the preceding phase history, not its outgoing pair. -/
theorem pastIncoming_append_last (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    pastIncoming schedule hpath presentations bound (Fin.last count)
        (definition73GrowingHistoryAppend count (history, output)) =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
        (⟨count, by omega⟩ : Fin M.atomCount)
        (definition73GrowingHistoryPhaseProjection count history) := by
  exact congrArg (fun earlier : Definition73GrowingHistoryPrefix d M count =>
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
      (⟨count, by omega⟩ : Fin M.atomCount)
      (definition73GrowingHistoryPhaseProjection count earlier))
    ((definition73GrowingHistoryTruncation_append (Nat.le_refl count) history output).trans
      (congrFun (definition73GrowingHistoryTruncation_self count) history))

/-- Restored selected clocks do not change ANY actual earlier incoming
pair, including a selected atom's own input and shared owner-line data. -/
theorem pastIncoming_restoreClocks (bound : count ≤ M.atomCount) (position : Fin count)
    (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    pastIncoming schedule hpath presentations bound position
        (restoreClocks selection clocks history) =
      pastIncoming schedule hpath presentations bound position history := rfl

end

end Boltzmann.Molecule.SelectedClockPrefix
