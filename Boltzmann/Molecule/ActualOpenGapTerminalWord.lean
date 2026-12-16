module

public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate

/-!
# A genuine contact-free terminal gap forces the empty collision word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
Suppose the SAME original tuple has no genuine strict contact on any
distinct pair at the lower endpoint, and its whole open interval has
the existing genuine no-contact gate. Any admitted collision word on
that interval must then be empty: a head would have a selected genuine
contact strictly inside the interval, contradicting the whole gap.

Both gap and endpoint conditions remain explicit geometric premises.
Their actual reduction consumers must derive them from the actual
certificate and the uniform exceptional-set results. Endpoints need
not be ordered; in reversed or empty intervals the cons gate is already
impossible. No collision-time count, phase alignment, disjoint partition
or selected-flow assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- No contact at the lower endpoint or inside the whole OPEN gap leaves
only the empty word. Every test concerns the literal original tuple. -/
theorem definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (phases : Definition73LinePhaseConfiguration d M) (start stop : ℝ)
    (gap : definition73ActualCollisionOpenGapGate epsilon start stop phases)
    (noLower : ∀ left right : M.Line, left ≠ right →
      ¬ (start ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          start • ((phases left).2 - (phases right).2)‖ = epsilon))
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : definition73ActualCollisionWordOpenGapGate he word start stop phases) :
    word = [] := by
  cases word with
  | nil => rfl
  | cons head tail =>
      have member : (phases head.1.1, phases head.1.2) ∈
          definition73StrictIncomingContactDomain epsilon := admitted.1
      let selected := definition73ActualCollisionContactTime epsilon
        (phases head.1.1, phases head.1.2)
      have strictlyAfter : start < selected := by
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
      exact (gap head.1.1 head.1.2 head.2 member
        ⟨strictlyAfter, admitted.2.2.1⟩).elim

end

end Boltzmann.Molecule
