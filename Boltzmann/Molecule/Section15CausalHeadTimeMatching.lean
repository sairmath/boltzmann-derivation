module

public import Boltzmann.Molecule.Section15CausalWordGate

/-!
# Matching actual next-event times using only the enabled-pair rule

Source: arXiv:2408.07818v3, Definitions 3.15 and 4.3 and Appendix A,
printed pages 29, 35 and 187--188. Both gaps use the SAME preceding
collision word. A candidate head is explicitly enabled by its own causal
word gate, and the distinguished actual event is separately proved enabled.
These two qualified exclusions force their selected times to agree.
An entirely contact-free enabled gap forces the candidate word to be empty.

The genuine lower-endpoint exclusion stays explicit. Neither grazing nor
simultaneous contacts are silently excluded by finite history or an open
gap. These are pointwise geometric lemmas for the later physical rigidity
argument, not that argument's boundary-genericity or flow conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-- An enabled actual event and the same-history gap determine the next
time of every admitted causal word. Disabled contacts are never tested. -/
theorem section15CausalWordGate_head_time_eq
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M)
    (start event stop : ℝ) (afterStart : start < event) (beforeStop : event < stop)
    (first second : M.Line) (different : first ≠ second)
    (enabled : section15LineWordPairEnabled reading Lambda Gamma past first second)
    (incoming : event ∈ definition73IncomingTimes
      ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2))
    (radius : ‖(phases first).1 - (phases second).1 +
      event • ((phases first).2 - (phases second).2)‖ = epsilon)
    (gap : section15CausalOpenGapGate reading Lambda Gamma past epsilon start event phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : section15CausalWordGate he reading Lambda Gamma word past start stop phases) :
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
      change section15CausalOpenGapGate reading Lambda Gamma past epsilon start stop phases at admitted
      apply False.elim
      apply admitted first second different enabled eventMember
      rw [eventSelected]
      exact ⟨afterStart, beforeStop⟩
  | cons head tail =>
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
theorem section15CausalWordGate_eq_nil_of_no_contact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M) (start stop : ℝ)
    (gap : section15CausalOpenGapGate reading Lambda Gamma past epsilon start stop phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : section15CausalWordGate he reading Lambda Gamma word past start stop phases) :
    word = [] := by
  cases word with
  | nil => rfl
  | cons head tail =>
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
