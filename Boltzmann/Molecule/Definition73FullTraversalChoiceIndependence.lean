module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory

/-!
# Actual full-traversal independence of the Definition 7.3 phase path

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Remark 7.4(1),
printed pages 26 and 64. Two genuine source walks with the same incoming
edge and the same non-bond terminal edge have identical real phase paths.
Their initial atoms, first upper edges and successive parent atoms are
identified using the actual original same-side and serial-pair uniqueness.
A finish/step mismatch would make the common terminal edge a bond.

This comparison proves equality of the ENTIRE path functions without
assuming equal lists, equal starting indices, nodup, time order, contact,
regularity or a supplied traversal alignment. It uses no equality of
dependent traversal witnesses and no private edge-cell reader.

At the actual original bottom and top ends, the existence of a walk
excludes the empty-bottom branch, and actual top-end membership excludes
bond form. Every such complete walk therefore gives the existing chosen
line path on ALL real queries. An empty line still has its original free
transport path and admits no spurious nonempty traversal. No trajectory
admissibility, clock restriction, layer or physical-indicator claim follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable {M : RawIncidence} {d : ℕ}

namespace LineTraversal

/-- Genuine walks with the same incoming edge and common non-bond terminal
edge have identical phase paths, even when their starting atom indices are
initially different. All comparisons of actual ports and edges are derived. -/
theorem definition73PhasePath_eq_of_nonbond_terminal
    {incoming top : M.Edge} {firstStart : M.Atom}
    (first : M.LineTraversal incoming firstStart top) (hpath : M.LinePathWellFormed)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (hterminal : M.edgeForm top ≠ .bond) :
    ∀ {secondStart : M.Atom} (second : M.LineTraversal incoming secondStart top),
      first.definition73PhasePath phases times = second.definition73PhasePath phases times := by
  revert hterminal
  induction first with
  | @finish incoming top start serial =>
      intro hterminal secondStart second
      have starts : start = secondStart := hpath.eq_atom_of_edgeAtAtomOnSide
        serial.1 second.edgeAtAtomOnSide_incoming
      subst secondStart
      cases second with
      | finish otherSerial => rfl
      | @step _ otherBond _ _ otherParent otherSerial otherVia otherRest =>
          have heads : top = otherBond :=
            (M.serialAt_edges_eq_of_same_atom_line hpath
              (line := M.lineOfEdge incoming) rfl rfl serial otherSerial).2
          exact False.elim (hterminal ((congrArg M.edgeForm heads).trans otherVia.1))
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro hterminal secondStart second
      have starts : child = secondStart := hpath.eq_atom_of_edgeAtAtomOnSide
        serial.1 second.edgeAtAtomOnSide_incoming
      subst secondStart
      cases second with
      | finish otherSerial =>
          have heads : bond = top :=
            (M.serialAt_edges_eq_of_same_atom_line hpath
              (line := M.lineOfEdge incoming) rfl rfl serial otherSerial).2
          exact False.elim (hterminal ((congrArg M.edgeForm heads).symm.trans parentVia.1))
      | @step _ otherBond _ _ otherParent otherSerial otherVia otherRest =>
          have heads : bond = otherBond :=
            (M.serialAt_edges_eq_of_same_atom_line hpath
              (line := M.lineOfEdge incoming) rfl rfl serial otherSerial).2
          subst otherBond
          have parents : parent = otherParent := hpath.eq_atom_of_edgeAtAtomOnSide
            parentVia.2.1 otherVia.2.1
          subst otherParent
          have tails := ih hterminal otherRest
          funext query
          change (if query ≤ times child then Kinetic.freeTransport query (phases incoming)
              else rest.definition73PhasePath phases times query) =
            (if query ≤ times child then Kinetic.freeTransport query (phases incoming)
              else otherRest.definition73PhasePath phases times query)
          rw [tails]

end LineTraversal

namespace LinePathWellFormed

/-- ANY genuine full walk from the actual bottom end to the actual top end
gives the existing chosen line phase path as an entire real-valued function.
No separately supplied nonempty, nodup, coverage or choice-agreement premise
is necessary. -/
theorem definition73LinePhasePath_eq_of_fullTraversal (hpath : M.LinePathWellFormed)
    (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    hpath.definition73LinePhasePath line phases times = walk.definition73PhasePath phases times := by
  have nonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty start .bottom
      walk.edgeAtAtomOnSide_incoming
  have nonbond : M.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .bond := by
    intro bond
    have endMember := ((M.isTopEnd_iff _).mp (hpath.lineEnds.topEndOf line).2).1
    simp [bond] at endMember
  rw [definition73LinePhasePath, dite_eq_right nonempty]
  exact (hpath.definition73CertifiedLineTraversal line nonempty).2.1.definition73PhasePath_eq_of_nonbond_terminal
    hpath phases times nonbond walk

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
