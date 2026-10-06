module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.LineTraversalEndFibers

/-!
# Exact original edge-time cells on every particle line

Locked source: arXiv:2408.07818v3, Definition 3.1(1c)--(2), Definition 3.7,
Definition 3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
An original edge's time cell is defined by its actual incidences: the
query is strictly after every top-side incident event and at or before
every bottom-side incident event. Thus the convention is incoming at the
event itself. The inequalities use the original real atom times and the
literal nonnegative query, without truncating or altering any clock.

The original complete line traversal and strict parent order prove that
every query belongs to exactly one owned edge cell. The proof recursively
uses actual serial edges and parent bonds. Empty lines have their original
singleton edge and its full time cell. No arbitrary ordering of the edge
fiber, edge-count surrogate, phase comparison, time injectivity, collision
condition or supplied coverage/equivalence is used.

This is a temporal partition, not a free-flight or maximal-piece theorem.
For arbitrary real atom times some edge cells can be empty; no per-edge
nonemptiness or horizon-intersection claim is made here. In particular,
the theorem does not itself construct a topological reduction, prescribed
dynamics, a physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

/-- Literal incoming-convention time cell of one original edge. The
upper and lower constraints come from actual opposite-side incidences. -/
def definition73EdgeTimeCell (times : Definition73RealAtomTimes M)
    (edge : M.Edge) : Set ℝ≥0 :=
  {query | (∀ atom, M.EdgeAtAtomOnSide atom .top edge → times atom < (query : ℝ)) ∧
    (∀ atom, M.EdgeAtAtomOnSide atom .bottom edge → (query : ℝ) ≤ times atom)}

private theorem time_lt_of_mem_edgeCell_of_ne_incoming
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

private theorem existsUnique_cell_edge_of_traversal
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (query : ℝ≥0)
    (lowerBound : ∀ atom, M.EdgeAtAtomOnSide atom .top incoming → times atom < (query : ℝ))
    (upperBound : ∀ atom, M.EdgeAtAtomOnSide atom .bottom top → (query : ℝ) ≤ times atom) :
    ∃! edge : M.Edge, edge ∈ walk.edges ∧ query ∈ definition73EdgeTimeCell times edge := by
  revert lowerBound upperBound
  induction walk with
  | @finish incoming top start serial =>
      intro lowerBound upperBound
      by_cases before : (query : ℝ) ≤ times start
      · refine ⟨incoming, ⟨by simp, lowerBound, ?_⟩, ?_⟩
        · intro atom incidence
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.1
          simpa only [equal] using before
        · intro edge properties
          by_contra different
          exact (not_lt_of_ge before)
            (time_lt_of_mem_edgeCell_of_ne_incoming
              (.finish serial) times horder properties.1 different properties.2)
      · have after : times start < (query : ℝ) := lt_of_not_ge before
        refine ⟨top, ⟨by simp, ?_, upperBound⟩, ?_⟩
        · intro atom incidence
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.2.1
          simpa only [equal] using after
        · intro edge properties
          simp only [RawIncidence.LineTraversal.edges, List.mem_cons,
            List.not_mem_nil, or_false] at properties
          rcases properties.1 with equal | equal
          · subst edge
            exact False.elim (before (properties.2.2 _ serial.1))
          · exact equal
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro lowerBound upperBound
      by_cases before : (query : ℝ) ≤ times child
      · refine ⟨incoming, ⟨by simp, lowerBound, ?_⟩, ?_⟩
        · intro atom incidence
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.1
          simpa only [equal] using before
        · intro edge properties
          by_contra different
          exact (not_lt_of_ge before)
            (time_lt_of_mem_edgeCell_of_ne_incoming
              (.step serial parentVia rest) times horder properties.1 different properties.2)
      · have after : times child < (query : ℝ) := lt_of_not_ge before
        have bondLower : ∀ atom, M.EdgeAtAtomOnSide atom .top bond →
            times atom < (query : ℝ) := by
          intro atom incidence
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.2.1
          simpa only [equal] using after
        obtain ⟨edge, properties, unique⟩ := ih bondLower upperBound
        refine ⟨edge, ⟨List.mem_cons_of_mem incoming properties.1, properties.2⟩, ?_⟩
        intro other otherProperties
        simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at otherProperties
        rcases otherProperties.1 with equal | member
        · subst other
          exact False.elim (before (otherProperties.2.2 _ serial.1))
        · exact unique other ⟨member, otherProperties.2⟩

namespace RawIncidence.LinePathWellFormed

/-- Every nonnegative query belongs to exactly one original edge of its
line. Complete original traversal coverage and strict parent order derive
both existence and uniqueness, including empty lines and query zero. -/
theorem existsUnique_edge_mem_definition73EdgeTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (line : M.Line) (query : ℝ≥0) :
    ∃! edge : M.Edge,
      M.lineOfEdge edge = line ∧ query ∈ definition73EdgeTimeCell times edge := by
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · refine ⟨(hpath.lineEnds.bottomEndOf line).1,
      ⟨hpath.lineEnds.lineOfEdge_bottomEndOf line, ?_⟩, ?_⟩
    · constructor
      · intro atom incidence
        exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .top incidence)
      · intro atom incidence
        exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .bottom incidence)
    · intro edge properties
      have member := (M.mem_edgesOfLine line edge).mpr properties.1
      rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty] at member
      simpa only [Finset.mem_singleton] using member
  · let chosen := hpath.definition73CertifiedLineTraversal line empty
    have topNonempty := (hpath.exists_traversal_of_bottom_not_emptyEnd line empty).1
    have lowerBound : ∀ atom,
        M.EdgeAtAtomOnSide atom .top (hpath.lineEnds.bottomEndOf line).1 →
          times atom < (query : ℝ) := by
      intro atom incidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
        (hpath.lineEnds.bottomEndOf line).2 empty atom incidence)
    have upperBound : ∀ atom,
        M.EdgeAtAtomOnSide atom .bottom (hpath.lineEnds.topEndOf line).1 →
          (query : ℝ) ≤ times atom := by
      intro atom incidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
        (hpath.lineEnds.topEndOf line).2 topNonempty atom incidence)
    obtain ⟨edge, properties, unique⟩ := existsUnique_cell_edge_of_traversal
      chosen.2.1 hpath times horder query lowerBound upperBound
    refine ⟨edge, ⟨chosen.2.1.lineOfEdge_eq_of_mem_edges
      (hpath.lineEnds.lineOfEdge_bottomEndOf line) properties.1, properties.2⟩, ?_⟩
    intro other otherProperties
    apply unique other
    refine ⟨?_, otherProperties.2⟩
    apply List.mem_toFinset.mp
    rw [chosen.2.2.2.2]
    exact (M.mem_edgesOfLine line other).mpr otherProperties.1

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
