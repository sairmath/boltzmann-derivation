module

public import Boltzmann.Molecule.Definition73EdgeTimeCells

/-!
# The actual assembled phase on every original edge time cell

Locked source: arXiv:2408.07818v3, Definition 3.1(1c)--(2),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
At every literal nonnegative query in an original edge's incidence time
cell, the actual assembled particle is free transport of that edge's
original phase. The particle label is exactly its original line label.

Structural recursion follows the actual complete traversal. A cell of
the incoming edge gives the incoming branch inequality directly. For
any other recorded edge, its top incidence and the actual parent bonds
put the query strictly after the head event, permitting recursion into
the suffix. The public reader derives traversal membership from the
proved exact owned-edge fiber. An empty line retains its singleton edge.

No C/O kind, contact equation, regular-state hypothesis, phase alignment,
time injectivity, nonnegative atom-time assumption, horizon bound or
edge-count surrogate is used. Original atom times remain arbitrary real
numbers; the query and incoming endpoint convention are unchanged.
Some cells may be empty. No nonemptiness, maximality, trajectory-piece
equivalence, associated reduction or Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem headTime_lt_of_cell_of_ne_incoming
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {edge : M.Edge} (member : edge ∈ walk.edges) (different : edge ≠ incoming)
    {query : ℝ≥0} (cell : query ∈ definition73EdgeTimeCell times edge) :
    times start < (query : ℝ) := by
  induction walk generalizing edge with
  | finish serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with equal | equal
      · exact False.elim (different equal)
      · subst edge
        exact cell.1 _ serial.2.1
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
      rcases member with equal | member
      · exact False.elim (different equal)
      · by_cases equal : edge = bond
        · subst edge
          exact cell.1 _ serial.2.1
        · exact (horder parent child ⟨bond, parentVia⟩).trans (ih member equal cell)

private theorem phasePath_of_mem_edgeCell
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {edge : M.Edge} (member : edge ∈ walk.edges)
    {query : ℝ≥0} (cell : query ∈ definition73EdgeTimeCell times edge) :
    walk.definition73PhasePath phases times (query : ℝ) =
      Kinetic.freeTransport (query : ℝ) (phases edge) := by
  induction walk generalizing edge with
  | @finish incoming top atom serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with equal | equal
      · subst edge
        exact (RawIncidence.LineTraversal.finish serial).definition73PhasePath_of_le
          phases times (cell.2 atom serial.1)
      · subst edge
        simp only [RawIncidence.LineTraversal.definition73PhasePath,
          ite_eq_right (not_le_of_gt (cell.1 atom serial.2.1))]
  | @step incoming bond top child parent serial parentVia rest ih =>
      by_cases equal : edge = incoming
      · subst edge
        exact (RawIncidence.LineTraversal.step serial parentVia rest).definition73PhasePath_of_le
          phases times (cell.2 child serial.1)
      · have after : times child < (query : ℝ) :=
          headTime_lt_of_cell_of_ne_incoming
            (.step serial parentVia rest) times horder member equal cell
        have tailMember : edge ∈ rest.edges := by
          simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
          exact member.resolve_left equal
        simp only [RawIncidence.LineTraversal.definition73PhasePath,
          ite_eq_right (not_le_of_gt after)]
        exact ih tailMember cell

namespace RawIncidence.LinePathWellFormed

/-- The actual assembled particle reads the original edge phase on that
edge's literal incidence time cell. Original coverage and recursion supply
the reader; no phase or path-membership alignment is a public premise. -/
theorem definition73AssembledTrajectory_of_mem_edgeTimeCell
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (edge : M.Edge) (query : ℝ≥0) (cell : query ∈ definition73EdgeTimeCell times edge) :
    hpath.definition73AssembledTrajectory labels phases times query
        (labels (M.lineOfEdge edge)) =
      Kinetic.freeTransport (query : ℝ) (phases edge) := by
  rw [hpath.definition73AssembledTrajectory_line]
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 = .emptyEnd
  · have member : edge ∈ M.edgesOfLine (M.lineOfEdge edge) :=
      (M.mem_edgesOfLine _ _).mpr rfl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd _ empty] at member
    have equal : edge = (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 := by
      simpa only [Finset.mem_singleton] using member
    exact (hpath.definition73LinePhasePath_of_empty (M.lineOfEdge edge) empty
      phases times (query : ℝ)).trans
        (congrArg (fun current ↦ Kinetic.freeTransport (query : ℝ) (phases current)) equal.symm)
  · let chosen := hpath.definition73CertifiedLineTraversal (M.lineOfEdge edge) empty
    have member : edge ∈ chosen.2.1.edges := by
      apply List.mem_toFinset.mp
      rw [chosen.2.2.2.2]
      exact (M.mem_edgesOfLine _ _).mpr rfl
    simp only [definition73LinePhasePath, dite_eq_right empty]
    exact phasePath_of_mem_edgeCell chosen.2.1 phases times horder member cell

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
