module

public import Boltzmann.Molecule.Definition73GrowingLivePhaseReader

/-!
# The terminal growing-live reader is the original top-end phase

Locked source: arXiv:2408.07818v3, Definitions 3.1(1)--(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 25--27 and 64--65. The actual
child-before-parent schedule visits every original atom. Each nonempty
line's genuine top end is one of the presented top ports, so its edge is
written when that atom is visited. Once reached, it cannot be overwritten:
the actual next-bottom frontier reader would make that top end incident
on an atom's bottom side, contrary to the original end arity and side.

The empty-line case retains its single actual bottom/top edge. Thus the
terminal frontier is exactly the original top end of every original line.
The existing complete history chart and growing-live reader then recover
the original top phase for ANY all-edge/real-time state. No contact,
regularity, phase continuity across an atom, real-time ordering, or output
alignment is assumed. Stored times and both atom kinds are unrestricted.

These are literal edge and phase readers, not a top marginal measure
assertion, a physical terminal-time claim, prescribed dynamics, or a
change to any original end status or phase-space carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem frontier_topEnd_persists
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (line : M.Line)
    (nonempty : M.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (reached : schedule.definition73ScheduledFrontierEdges hpath presentations
      count hcount line = (hpath.lineEnds.topEndOf line).1)
    (later : ℕ) (hle : count ≤ later) (hlater : later ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges hpath presentations later hlater line =
      (hpath.lineEnds.topEndOf line).1 := by
  revert hlater
  induction later, hle using Nat.le_induction with
  | base =>
      intro hlater
      exact reached
  | succ later hle ih =>
      intro hlater
      have previousBound : later ≤ M.atomCount :=
        Nat.le_trans (Nat.le_succ later) hlater
      have previous := ih previousBound
      let index : Fin M.atomCount := ⟨later, Nat.lt_of_succ_le hlater⟩
      let presentation := presentations (schedule.atomAt index)
      have absent (port : M.Port)
          (member : port ∈ M.bottomPortsAt (schedule.atomAt index)) :
          line ≠ M.lineOfEdge (M.portEdge port) := by
        intro same
        have actual := schedule.definition73ScheduledFrontierEdges_bottomPort
          hpath presentations index port member
        rw [← same] at actual
        have edgeEq : M.portEdge port = (hpath.lineEnds.topEndOf line).1 :=
          actual.symm.trans previous
        exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
          (hpath.lineEnds.topEndOf line).2 nonempty (schedule.atomAt index)
          (edgeEq ▸ M.edgeAtAtomOnBottom_portEdge member)
      rw [definition73ScheduledFrontierEdges_succ]
      change Function.update
        (Function.update
          (schedule.definition73ScheduledFrontierEdges hpath presentations later previousBound)
          (M.lineOfEdge (M.portEdge presentation.bottomFirst))
          (M.portEdge presentation.topFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (M.portEdge presentation.topSecond) line = _
      rw [Function.update_of_ne (absent _ presentation.bottomSecond_mem),
        Function.update_of_ne (absent _ presentation.bottomFirst_mem)]
      exact previous

/-- After all original atoms have been visited, every original line's
actual frontier edge is its genuine top end, including the empty-line case. -/
theorem definition73ScheduledFrontierEdges_terminal
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (line : M.Line) :
    schedule.definition73ScheduledFrontierEdges hpath presentations
        M.atomCount le_rfl line = (hpath.lineEnds.topEndOf line).1 := by
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · exact (schedule.definition73ScheduledFrontierEdges_of_emptyLine
      hpath presentations line empty M.atomCount le_rfl).trans
        (hpath.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd line empty).symm
  · have nonempty := (hpath.exists_traversal_of_bottom_not_emptyEnd line empty).1
    obtain ⟨port, member, side⟩ :=
      ((M.isTopEnd_iff (hpath.lineEnds.topEndOf line).1).mp
        (hpath.lineEnds.topEndOf line).2).2.resolve_left nonempty
    have edgeEq : M.portEdge port = (hpath.lineEnds.topEndOf line).1 :=
      (M.mem_portsOfEdge _ port).mp member
    let index := schedule.indexOf (M.portAtom port)
    let presentation := presentations (schedule.atomAt index)
    have topMember : port ∈ M.topPortsAt (schedule.atomAt index) :=
      (M.mem_topPortsAt _ port).mpr
        ⟨(schedule.atomAt_indexOf (M.portAtom port)).symm, side⟩
    let pair : M.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    have different : M.lineOfEdge (M.portEdge presentation.bottomFirst) ≠
        M.lineOfEdge (M.portEdge presentation.bottomSecond) := pair.lineOfPortEdge_ne hpath
    have reached : schedule.definition73ScheduledFrontierEdges hpath presentations
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) line =
          (hpath.lineEnds.topEndOf line).1 := by
      rw [definition73ScheduledFrontierEdges_succ]
      change Function.update
        (Function.update
          (schedule.definition73ScheduledFrontierEdges hpath presentations index.val
            (Nat.le_of_lt index.isLt))
          (M.lineOfEdge (M.portEdge presentation.bottomFirst))
          (M.portEdge presentation.topFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (M.portEdge presentation.topSecond) line = _
      rcases presentation.top_exhaustive port topMember with first | second
      · have firstEdge : M.portEdge presentation.topFirst =
            (hpath.lineEnds.topEndOf line).1 :=
          (congrArg M.portEdge first).symm.trans edgeEq
        have owner : M.lineOfEdge (M.portEdge presentation.bottomFirst) = line :=
          presentation.first_serial.2.2.trans
            ((congrArg M.lineOfEdge firstEdge).trans (hpath.lineEnds.lineOfEdge_topEndOf line))
        have notSecond : line ≠ M.lineOfEdge (M.portEdge presentation.bottomSecond) :=
          fun same ↦ different (owner.trans same)
        rw [Function.update_of_ne notSecond, owner, Function.update_self]
        exact firstEdge
      · have secondEdge : M.portEdge presentation.topSecond =
            (hpath.lineEnds.topEndOf line).1 :=
          (congrArg M.portEdge second).symm.trans edgeEq
        have owner : M.lineOfEdge (M.portEdge presentation.bottomSecond) = line :=
          presentation.second_serial.2.2.trans
            ((congrArg M.lineOfEdge secondEdge).trans (hpath.lineEnds.lineOfEdge_topEndOf line))
        rw [owner, Function.update_self]
        exact secondEdge
    exact frontier_topEnd_persists schedule hpath presentations line nonempty
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) reached
      M.atomCount (Nat.succ_le_of_lt index.isLt) le_rfl

/-- The terminal growing-live reader of the actual complete coordinate
history reads every original top-end phase for ANY all-edge/time state. -/
theorem definition73GrowingLivePhaseReader_terminal_of_state
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    schedule.definition73GrowingLivePhaseReader hpath presentations M.atomCount le_rfl
        (schedule.definition73GrowingHistoryPrefixProjection le_rfl
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) =
      fun line ↦ state.1 (hpath.lineEnds.topEndOf line).1 := by
  rw [definition73GrowingLivePhaseReader_prefixProjection,
    MeasurableEquiv.symm_apply_apply]
  funext line
  rw [schedule.definition73ScheduledFrontierEdges_terminal hpath presentations line]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
