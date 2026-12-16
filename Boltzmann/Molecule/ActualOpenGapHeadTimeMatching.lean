module

public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate

/-!
# Exact first contact-time matching from genuine open-gap constraints

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
On the complete ORIGINAL line tuple, a distinguished genuine strict
contact lies strictly between the two real endpoints. Its preceding
OPEN gap is checked for every original pair, and genuine strict contact
at the LOWER endpoint is explicitly excluded for every distinct pair.

Every admitted open-gap collision word then has a head, and the head's
actual state-dependent selected time equals the distinguished event time.
The empty word contradicts the displayed genuine contact. A head at the
lower endpoint contradicts the selector's own contact specification.
The two genuine open gaps rule out either strict ordering of the event
and the head time. No supplied contact-time matching is used.

The endpoint exclusion and preceding gap are EXPLICIT geometric premises
of this generic lemma. Their actual-trajectory consumers must derive
them separately; no genericity assumption is silently added to an actual
global theorem. This result does not identify the head pair, its ordering,
its output, a recursive trajectory, or a disjoint word partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- A genuine event inside the window, with its preceding open gap and
no lower-endpoint strict contact, determines the head TIME of every
admitted word. All pair, domain and time tests use the original tuple. -/
theorem definition73ActualCollisionWordOpenGapGate_head_time_eq
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases : Definition73LinePhaseConfiguration d M)
    (start event stop : ℝ) (afterStart : start < event) (beforeStop : event < stop)
    (first second : M.Line) (different : first ≠ second)
    (incoming : event ∈ definition73IncomingTimes
      ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2))
    (radius : ‖(phases first).1 - (phases second).1 +
      event • ((phases first).2 - (phases second).2)‖ = epsilon)
    (gap : definition73ActualCollisionOpenGapGate epsilon start event phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : definition73ActualCollisionWordOpenGapGate he word start stop phases) :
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
      change definition73ActualCollisionOpenGapGate epsilon start stop phases at admitted
      apply False.elim
      apply admitted first second different eventMember
      rw [eventSelected]
      exact ⟨afterStart, beforeStop⟩
  | cons head tail =>
      have member : (phases head.1.1, phases head.1.2) ∈
          definition73StrictIncomingContactDomain epsilon := admitted.1
      let selected := definition73ActualCollisionContactTime epsilon
        (phases head.1.1, phases head.1.2)
      have headAfterStart : start < selected := by
        by_contra notAfter
        have atStart : selected = start :=
          le_antisymm (le_of_not_gt notAfter) admitted.2.1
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
        have excluded := admitted.2.2.2.1 first second different eventMember
        apply excluded
        rw [eventSelected]
        exact ⟨afterStart, eventBefore⟩
      · apply le_of_not_gt
        intro headBefore
        exact gap head.1.1 head.1.2 head.2 member ⟨headAfterStart, headBefore⟩

end

end Boltzmann.Molecule
