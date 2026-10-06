module

public import Boltzmann.Molecule.ActualHistoryWordFilter

/-!
# Exact geometry of the existing history-filter word gate

Expose the existing chronological conjunction and extra history filter
without changing either definition. With the same preceding word, the
actual enabled event and a competing admitted head force the same contact
time. An enabled contact-free terminal interval forces an empty word.
The lower-endpoint exclusion remains explicit and must be discharged from
actual boundary genericity, not inferred from finite history.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- The empty word retains exactly its enabled-pair open-gap filter. -/
theorem definition73HistoryWordGate_nil_iff
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73HistoryWordGate positive rule [] past start stop phases ↔
      definition73HistoryWordOpenGap rule past epsilon start stop phases := by
  simp only [definition73HistoryWordGate, definition73ActualCollisionWordChronologicalGate,
    definition73HistoryWordFilter, true_and]

/-- The separate existing chronological and history tests have the exact
recursive conjunction used by physical head matching. -/
theorem definition73HistoryWordGate_cons_iff
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73HistoryWordGate positive rule (head :: word) past start stop phases ↔
      rule past head.1.1 head.1.2 ∧
      phases ∈ (definition73ActualCollisionBranch positive head.1.1 head.1.2 head.2).source ∧
      start ≤ definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) ∧
      definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) < stop ∧
      definition73HistoryWordOpenGap rule past epsilon start
        (definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2)) phases ∧
      definition73HistoryWordGate positive rule word (past ++ [head])
        (definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2)) stop
        (definition73ActualCollisionBranch positive head.1.1 head.1.2 head.2 phases) := by
  simp only [definition73HistoryWordGate, definition73ActualCollisionWordChronologicalGate,
    definition73HistoryWordFilter]
  tauto

/-- An enabled actual event and the same-history gap determine the next
time of every admitted history word. Disabled contacts are never tested. -/
theorem definition73HistoryWordGate_head_time_eq
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M)
    (start event stop : ℝ) (afterStart : start < event) (beforeStop : event < stop)
    (first second : M.Line) (different : first ≠ second)
    (enabled : rule past first second)
    (incoming : event ∈ definition73IncomingTimes
      ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2))
    (radius : ‖(phases first).1 - (phases second).1 +
      event • ((phases first).2 - (phases second).2)‖ = epsilon)
    (gap : definition73HistoryWordOpenGap rule past epsilon start event phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : definition73HistoryWordGate he rule word past start stop phases) :
    ∃ (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
      (tail : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
      word = head :: tail ∧
      definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
        event := by
  have eventMember : (phases first, phases second) ∈
      definition73StrictIncomingContactDomain epsilon := ⟨event, incoming, radius⟩
  have eventSelected : definition73ActualCollisionContactTime epsilon
      (phases first, phases second) = event :=
    definition73ActualCollisionContactTime_eq_of_contact epsilon
      (phases first, phases second) incoming radius
  cases word with
  | nil =>
      rw [definition73HistoryWordGate_nil_iff] at admitted
      apply False.elim
      apply admitted first second different enabled eventMember
      rw [eventSelected]
      exact ⟨afterStart, beforeStop⟩
  | cons head tail =>
      rw [definition73HistoryWordGate_cons_iff] at admitted
      have member : (phases head.1.1, phases head.1.2) ∈
          definition73StrictIncomingContactDomain epsilon := admitted.2.1
      let selected := definition73ActualCollisionContactTime epsilon
        (phases head.1.1, phases head.1.2)
      have headAfterStart : start < selected := by
        by_contra notAfter
        have atStart : selected = start :=
          le_antisymm (le_of_not_gt notAfter) admitted.2.2.1
        have contact := definition73ActualCollisionContactTime_spec epsilon
          (z := (phases head.1.1, phases head.1.2)) member
        change selected ∈ definition73IncomingTimes
            ((phases head.1.1).1 - (phases head.1.2).1)
            ((phases head.1.1).2 - (phases head.1.2).2) ∧
          ‖(phases head.1.1).1 - (phases head.1.2).1 +
            selected • ((phases head.1.1).2 - (phases head.1.2).2)‖ = epsilon at contact
        rw [atStart] at contact
        exact noLower head.1.1 head.1.2 head.2 contact
      refine ⟨head, tail, rfl, ?_⟩
      apply le_antisymm
      · apply le_of_not_gt
        intro eventBefore
        have excluded := admitted.2.2.2.2.1 first second different enabled eventMember
        apply excluded
        rw [eventSelected]
        exact ⟨afterStart, eventBefore⟩
      · apply le_of_not_gt
        intro headBefore
        exact gap head.1.1 head.1.2 head.2 admitted.1 member ⟨headAfterStart, headBefore⟩

/-- If the entire enabled gap is contact-free, no nonempty admitted word
can remain. Lower-boundary contacts are handled by their explicit premise. -/
theorem definition73HistoryWordGate_eq_nil_of_no_contact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M) (start stop : ℝ)
    (gap : definition73HistoryWordOpenGap rule past epsilon start stop phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : definition73HistoryWordGate he rule word past start stop phases) :
    word = [] := by
  cases word with
  | nil => rfl
  | cons head tail =>
      rw [definition73HistoryWordGate_cons_iff] at admitted
      have member : (phases head.1.1, phases head.1.2) ∈
          definition73StrictIncomingContactDomain epsilon := admitted.2.1
      let selected := definition73ActualCollisionContactTime epsilon
        (phases head.1.1, phases head.1.2)
      have strictlyAfter : start < selected := by
        by_contra notAfter
        have atStart : selected = start :=
          le_antisymm (le_of_not_gt notAfter) admitted.2.2.1
        have contact := definition73ActualCollisionContactTime_spec epsilon
          (z := (phases head.1.1, phases head.1.2)) member
        change selected ∈ definition73IncomingTimes
            ((phases head.1.1).1 - (phases head.1.2).1)
            ((phases head.1.1).2 - (phases head.1.2).2) ∧
          ‖(phases head.1.1).1 - (phases head.1.2).1 +
            selected • ((phases head.1.1).2 - (phases head.1.2).2)‖ = epsilon at contact
        rw [atStart] at contact
        exact noLower head.1.1 head.1.2 head.2 contact
      exact (gap head.1.1 head.1.2 head.2 admitted.1 member
        ⟨strictlyAfter, admitted.2.2.2.1⟩).elim

end

end Boltzmann.Molecule
