module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Literal original-line frontier edges of a finite atom prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 26--27 and 64--65. The
frontier starts at the actual bottom edge of EVERY original particle
line. Visiting an atom replaces the entries for its two ordered branch
owners by the corresponding literal top edges. All other entries remain.

This is a bounded recursion on the existing child-before-parent atom
schedule, not on physical event times. The carrier is the original Line
type throughout, including all empty lines. Seriality proves that each
entry retains its original owner; an empty line is never updated.
There is no phase, contact, regularity, layer or real-time-injectivity
premise. The next-input/latest-writer identification is a separate proof
using actual line traversals; it is not included as a recursion hypothesis.
No live-phase measure, kernel factorization or time-nullity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical

noncomputable section

variable {M : RawIncidence}

/-- Start at actual bottom ends and advance precisely the two original
branch owners to their literal outgoing edges at each scheduled atom. -/
def definition73ScheduledFrontierEdges
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    (count : ℕ) → count ≤ M.atomCount → M.Line → M.Edge
  | 0, _ => fun line ↦ (hpath.lineEnds.bottomEndOf line).1
  | count + 1, hcount =>
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      Function.update
        (Function.update
          (definition73ScheduledFrontierEdges schedule hpath presentations count
            (Nat.le_trans (Nat.le_succ count) hcount))
          (M.lineOfEdge (M.portEdge presentation.bottomFirst))
          (M.portEdge presentation.topFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (M.portEdge presentation.topSecond)

/-- The empty prefix retains the actual bottom edge on every original line. -/
theorem definition73ScheduledFrontierEdges_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hzero : 0 ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges hpath presentations 0 hzero =
      fun line ↦ (hpath.lineEnds.bottomEndOf line).1 := rfl

/-- The next prefix is the literal ordered two-line update; every other
line is untouched by the two actual function updates. -/
theorem definition73ScheduledFrontierEdges_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count + 1 ≤ M.atomCount) :
    let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
    let presentation := presentations (schedule.atomAt index)
    schedule.definition73ScheduledFrontierEdges hpath presentations (count + 1) hcount =
      Function.update
        (Function.update
          (schedule.definition73ScheduledFrontierEdges hpath presentations count
            (Nat.le_trans (Nat.le_succ count) hcount))
          (M.lineOfEdge (M.portEdge presentation.bottomFirst))
          (M.portEdge presentation.topFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (M.portEdge presentation.topSecond) := rfl

/-- Every frontier entry remains an actual edge of its original line. -/
theorem lineOfEdge_definition73ScheduledFrontierEdges
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ M.atomCount) (line : M.Line) :
    M.lineOfEdge
      (schedule.definition73ScheduledFrontierEdges hpath presentations count hcount line) =
        line := by
  revert hcount
  induction count with
  | zero =>
      intro hcount
      exact hpath.lineEnds.lineOfEdge_bottomEndOf line
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      rw [definition73ScheduledFrontierEdges_succ]
      by_cases second : line = M.lineOfEdge (M.portEdge presentation.bottomSecond)
      · subst line
        rw [Function.update_self]
        exact presentation.second_serial.2.2.symm
      · rw [Function.update_of_ne second]
        by_cases first : line = M.lineOfEdge (M.portEdge presentation.bottomFirst)
        · subst line
          rw [Function.update_self]
          exact presentation.first_serial.2.2.symm
        · rw [Function.update_of_ne first]
          exact ih (Nat.le_trans (Nat.le_succ count) hcount)

/-- An actual empty original line retains its original bottom edge at
every prefix, including the empty atom carrier and the terminal count. -/
theorem definition73ScheduledFrontierEdges_of_emptyLine
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (line : M.Line)
    (hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges hpath presentations count hcount line =
      (hpath.lineEnds.bottomEndOf line).1 := by
  have absent (atom : M.Atom) (port : M.Port) (member : port ∈ M.bottomPortsAt atom) :
      line ≠ M.lineOfEdge (M.portEdge port) := by
    intro same
    have atomMember : atom ∈ M.atomsOnLine line :=
      (M.mem_atomsOnLine line atom).mpr
        ⟨port, ((M.mem_bottomPortsAt atom port).mp member).1, same.symm⟩
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty] at atomMember
    exact Finset.notMem_empty atom atomMember
  revert hcount
  induction count with
  | zero =>
      intro hcount
      rfl
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      rw [definition73ScheduledFrontierEdges_succ,
        Function.update_of_ne (absent _ _ presentation.bottomSecond_mem),
        Function.update_of_ne (absent _ _ presentation.bottomFirst_mem)]
      exact ih (Nat.le_trans (Nat.le_succ count) hcount)

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
