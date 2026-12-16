module

public import Boltzmann.Molecule.Definition73ScheduledFrontierEdges
public import Boltzmann.Molecule.Definition73EdgeTimeCells

/-!
# Literal scheduled frontiers at a strict-past time cut

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c)--(2), 3.7,
3.8 and 7.3, and Remark 7.4(1). A prefix of the actual child-before-parent
atom schedule has an exact incidence boundary: every top-side incident
atom has already been visited and every bottom-side incident atom has
not yet been visited. The proof uses the literal two-line updates,
oriented parent bonds, and exhaustive actual bottom ports.

Consequently, any schedule cut consisting precisely of the events
STRICTLY earlier than a query places every original frontier edge in
its actual incoming-convention time cell. Events equal to the query
remain unvisited. There is no time injectivity, strict terminal-time,
phase regularity, generic initial-condition, or null-set premise.
This module does not construct a chronological schedule or identify
a physical trajectory with the frontier; those are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

/-- On each literal original-line frontier, top incidence is strictly
before the cut and bottom incidence is at or after the cut. This is a
purely combinatorial invariant of the existing actual schedule. -/
theorem definition73ScheduledFrontierEdges_incidence_index_bounds
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ M.atomCount) (line : M.Line) :
    (∀ atom, M.EdgeAtAtomOnSide atom .top
        (schedule.definition73ScheduledFrontierEdges hpath presentations
          count hcount line) → (schedule.indexOf atom).val < count) ∧
      (∀ atom, M.EdgeAtAtomOnSide atom .bottom
        (schedule.definition73ScheduledFrontierEdges hpath presentations
          count hcount line) → count ≤ (schedule.indexOf atom).val) := by
  revert hcount
  induction count with
  | zero =>
      intro hcount
      constructor
      · intro atom incidence
        change M.EdgeAtAtomOnSide atom .top
          (hpath.lineEnds.bottomEndOf line).1 at incidence
        by_cases hempty :
            M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
        · exact False.elim
            (hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .top incidence)
        · exact False.elim
            (hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
              (hpath.lineEnds.bottomEndOf line).2 hempty atom incidence)
      · intro atom _
        exact Nat.zero_le _
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      have topBounds (edge : M.Edge)
          (htop : M.EdgeAtAtomOnSide (schedule.atomAt index) .top edge) :
          (∀ atom, M.EdgeAtAtomOnSide atom .top edge →
            (schedule.indexOf atom).val < count + 1) ∧
          (∀ atom, M.EdgeAtAtomOnSide atom .bottom edge →
            count + 1 ≤ (schedule.indexOf atom).val) := by
        constructor
        · intro atom incidence
          have equal : atom = schedule.atomAt index :=
            hpath.eq_atom_of_edgeAtAtomOnSide incidence htop
          subst atom
          rw [indexOf_atomAt]
          exact Nat.lt_succ_self count
        · intro atom incidence
          have later :
              schedule.indexOf (schedule.atomAt index) < schedule.indexOf atom :=
            schedule.indexOf_lt_of_parentVia
              ⟨hpath.definition73EdgeForm_eq_bond_of_bottom_top incidence htop,
                incidence, htop⟩
          rw [indexOf_atomAt] at later
          exact Nat.succ_le_of_lt later
      rw [definition73ScheduledFrontierEdges_succ]
      by_cases second : line = M.lineOfEdge (M.portEdge presentation.bottomSecond)
      · subst line
        rw [Function.update_self]
        apply topBounds
        simpa only [Definition73AtomBranchPresentation.topEdgeAtSlot_one] using
          presentation.topEdgeAtSlot_incidence 1
      · rw [Function.update_of_ne second]
        by_cases first : line = M.lineOfEdge (M.portEdge presentation.bottomFirst)
        · subst line
          rw [Function.update_self]
          apply topBounds
          simpa only [Definition73AtomBranchPresentation.topEdgeAtSlot_zero] using
            presentation.topEdgeAtSlot_incidence 0
        · rw [Function.update_of_ne first]
          have hprevious : count ≤ M.atomCount :=
            Nat.le_trans (Nat.le_succ count) hcount
          have previous := ih hprevious
          have owner := schedule.lineOfEdge_definition73ScheduledFrontierEdges
            hpath presentations count hprevious line
          constructor
          · intro atom incidence
            exact Nat.lt_trans (previous.1 atom incidence) (Nat.lt_succ_self count)
          · intro atom incidence
            have lower := previous.2 atom incidence
            have different : (schedule.indexOf atom).val ≠ count := by
              intro equal
              have atomEq : atom = schedule.atomAt index := by
                apply schedule.indexOf_injective
                rw [indexOf_atomAt]
                exact Fin.ext equal
              subst atom
              rcases (M.edgeAtAtomOnSide_iff (schedule.atomAt index) .bottom _).mp
                  incidence with ⟨port, portAtom, portSide, portEdge⟩
              have member : port ∈ M.bottomPortsAt (schedule.atomAt index) :=
                (M.mem_bottomPortsAt _ port).mpr ⟨portAtom, portSide⟩
              have portOwner : line = M.lineOfEdge (M.portEdge port) :=
                owner.symm.trans (congrArg M.lineOfEdge portEdge.symm)
              rcases presentation.bottom_exhaustive port member with left | right
              · exact first (portOwner.trans
                  (congrArg (fun p => M.lineOfEdge (M.portEdge p)) left))
              · exact second (portOwner.trans
                  (congrArg (fun p => M.lineOfEdge (M.portEdge p)) right))
            omega

/-- A genuine strict-past schedule cut gives the exact actual edge-time
cell on every original line. Equal-time atoms remain on the incoming side;
the clock is neither perturbed nor assumed injective. -/
theorem definition73ScheduledFrontierEdges_mem_edgeTimeCell
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (hcut : ∀ atom,
      (schedule.indexOf atom).val < count ↔ times atom < (query : ℝ))
    (line : M.Line) :
    query ∈ definition73EdgeTimeCell times
      (schedule.definition73ScheduledFrontierEdges hpath presentations
        count hcount line) := by
  have bounds := schedule.definition73ScheduledFrontierEdges_incidence_index_bounds
    hpath presentations count hcount line
  constructor
  · intro atom incidence
    exact (hcut atom).mp (bounds.1 atom incidence)
  · intro atom incidence
    apply le_of_not_gt
    intro earlier
    exact (Nat.not_lt_of_ge (bounds.2 atom incidence)) ((hcut atom).mpr earlier)

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
