module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.Definition73LineTraversalEventReaders

/-!
# Literal free flight on each original parent bond

Locked source: arXiv:2408.07818v3, Definition 3.1(1c), (2),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--67.
For an original parent bond, the actual assembled path is exactly free
transport of that bond's original virtual phase throughout the interval
strictly after its child event and at or before its parent event.
The child endpoint is excluded and the parent endpoint is included,
retaining the original incoming-value convention.

The proof follows genuine traversal membership and actual side-incidence
uniqueness. In the assembled statement membership in the internally chosen
complete traversal is derived from its exact original line fiber. An empty
line cannot contain the given bond. No path alignment, phase equation,
regular contact, atom kind, time injectivity or maximal-piece premise is
assumed. Real event times are not clamped; the physical query is nonnegative.
This is the complete bond-interval reader, not a maximality proof, segment
equivalence, topological reduction or Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

namespace LineTraversal

private theorem time_start_le_recorded
    {incoming top : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (member : atom ∈ walk.atoms) : times start ≤ times atom := by
  induction walk generalizing atom with
  | @finish incoming top start serial =>
      simp only [atoms, List.mem_singleton] at member
      subst atom
      exact le_rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact le_rfl
      · exact (horder parent child ⟨bond, parentVia⟩).le.trans (ih member)

/-- Every recorded original bond has its literal free-transport phase on
the whole incoming-value interval (child time, parent time]. -/
theorem definition73PhasePath_bond_interval
    {incoming top edge : M.Edge} {start parent child : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (bond : M.ParentVia edge parent child) (member : edge ∈ walk.edges)
    (query : ℝ) (hchild : times child < query) (hparent : query ≤ times parent) :
    walk.definition73PhasePath phases times query =
      Kinetic.freeTransport query (phases edge) := by
  induction walk with
  | @finish incoming top start serial =>
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · have equal := hpath.eq_atom_of_edgeAtAtomOnSide serial.1 bond.2.1
        have hbefore : query ≤ times start := by simpa only [equal] using hparent
        simp only [definition73PhasePath, ite_eq_left hbefore]
      · have equal := hpath.eq_atom_of_edgeAtAtomOnSide serial.2.1 bond.2.2
        have hafter : times start < query := by simpa only [equal] using hchild
        simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hafter)]
  | @step incoming next top start nextAtom serial parentVia rest ih =>
      by_cases equal : edge = incoming
      · subst edge
        have same := hpath.eq_atom_of_edgeAtAtomOnSide serial.1 bond.2.1
        have hbefore : query ≤ times start := by simpa only [same] using hparent
        simp only [definition73PhasePath, ite_eq_left hbefore]
      · have restMember : edge ∈ rest.edges := by
          simpa only [edges, List.mem_cons, equal, false_or] using member
        have atomMember : child ∈ (LineTraversal.step serial parentVia rest).atoms := by
          rcases hpath.eq_incoming_or_exists_transition_of_top_incidence
              (.step serial parentVia rest) member bond.2.2 with impossible | witness
          · exact False.elim (equal impossible)
          · obtain ⟨lower, transition⟩ := witness
            exact (LineTraversal.step serial parentVia rest).atom_mem_atoms_of_mem_transitions
              transition
        have hafter : times start < query :=
          ((LineTraversal.step serial parentVia rest).time_start_le_recorded
            times horder atomMember).trans_lt hchild
        simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hafter)]
        exact ih restMember

end LineTraversal

namespace LinePathWellFormed

/-- The actual normalized particle on a genuine original bond has that
bond's virtual phase throughout its full physical free-flight interval. -/
theorem definition73AssembledTrajectory_bond_interval
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {edge : M.Edge} {parent child : M.Atom} (bond : M.ParentVia edge parent child)
    (query : ℝ≥0) (hchild : times child < (query : ℝ))
    (hparent : (query : ℝ) ≤ times parent) :
    hpath.definition73AssembledTrajectory labels phases times query
        (labels (M.lineOfEdge edge)) = Kinetic.freeTransport (query : ℝ) (phases edge) := by
  let line := M.lineOfEdge edge
  have hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have membership : edge ∈ M.edgesOfLine line := (M.mem_edgesOfLine line edge).mpr rfl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty] at membership
    have same : edge = (hpath.lineEnds.bottomEndOf line).1 :=
      Finset.mem_singleton.mp membership
    have isBond := bond.1
    rw [same, empty] at isBond
    cases isBond
  let chosen := hpath.definition73CertifiedLineTraversal line hnonempty
  have member : edge ∈ chosen.2.1.edges := by
    apply List.mem_toFinset.mp
    rw [chosen.2.2.2.2]
    exact (M.mem_edgesOfLine line edge).mpr rfl
  rw [hpath.definition73AssembledTrajectory_line]
  change hpath.definition73LinePhasePath line phases times (query : ℝ) = _
  simp only [definition73LinePhasePath, dite_eq_right hnonempty]
  exact chosen.2.1.definition73PhasePath_bond_interval hpath phases times horder bond member
    (query : ℝ) hchild hparent

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
