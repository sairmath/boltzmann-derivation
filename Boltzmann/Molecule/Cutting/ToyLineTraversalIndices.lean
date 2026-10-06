module

public import Boltzmann.Molecule.LineTraversalIncidenceCoverage
public import Boltzmann.Molecule.LineCollisionGraph
public import Mathlib.Data.List.NodupEquivFin

/-!
# Actual indices of an original line traversal

The equivalences below send an index to the literal edge or atom read from
the original traversal list. Their inverses use `List.Nodup.getEquiv`, hence
the actual list index, rather than a comparison of cardinalities. The atom
fiber uses the existing completeness theorem for a traversal between the
original selected bottom and top ends.

At atom index `i`, the lower edge is edge `i` and the upper edge is edge
`i + 1`. This is the original bottom-to-top traversal direction. The list
length identity supplies only the two index bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

/-- The actual edge-list indices enumerate the original line's edge fiber. -/
noncomputable def toyEdgeIndexEquiv {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line) :
    Fin walk.edges.length ≃ {edge : M.Edge // M.lineOfEdge edge = line} := by
  classical
  exact (List.Nodup.getEquiv walk.edges hnodup).trans
    (Equiv.subtypeEquivRight fun edge => by
      rw [← List.mem_toFinset, hcoverage, M.mem_edgesOfLine])

/-- The edge equivalence reads the original list, without relabeling edges. -/
@[simp] theorem toyEdgeIndexEquiv_apply_val {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hnodup : walk.edges.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    (index : Fin walk.edges.length) :
    (walk.toyEdgeIndexEquiv hnodup hcoverage index).val = walk.edges.get index := rfl

/-- The actual atom-list indices enumerate the complete original atom-on-line
fiber. Completeness comes from the original selected-end traversal. -/
noncomputable def toyAtomIndexEquiv {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).val start
      (hpath.lineEnds.topEndOf line).val) (hnodup : walk.atoms.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line) :
    Fin walk.atoms.length ≃ {atom : M.Atom // M.AtomOnLine atom line} := by
  classical
  exact (List.Nodup.getEquiv walk.atoms hnodup).trans
    (Equiv.subtypeEquivRight fun atom => by
      rw [← List.mem_toFinset, ← M.mem_atomsOnLine]
      exact ⟨fun h => M.traversal_atoms_subset_atomsOnLine line walk hcoverage h,
        fun h => M.atomsOnLine_subset_traversal_atoms hpath line walk hcoverage h⟩)

/-- The atom equivalence retains each original atom literally. -/
@[simp] theorem toyAtomIndexEquiv_apply_val {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).val start
      (hpath.lineEnds.topEndOf line).val) (hnodup : walk.atoms.Nodup)
    (hcoverage : walk.edges.toFinset = M.edgesOfLine line)
    (index : Fin walk.atoms.length) :
    (toyAtomIndexEquiv hpath line walk hnodup hcoverage index).val =
      walk.atoms.get index := rfl

private theorem edges_get_zero {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (hzero : 0 < walk.edges.length) :
    walk.edges[0] = incoming := by
  cases walk <;> rfl

private theorem get_transition_mem {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (index : ℕ)
    (hatom : index < walk.atoms.length)
    (hlower : index < walk.edges.length) (hupper : index + 1 < walk.edges.length) :
    (walk.edges[index], walk.atoms[index], walk.edges[index + 1]) ∈
      walk.transitions := by
  induction walk generalizing index with
  | finish serial =>
      have hindex : index = 0 := by simpa using hatom
      subst index
      simp
  | @step incoming bond top child parent serial parentVia rest ih =>
      cases index with
      | zero =>
          have hzero : 0 < rest.edges.length := by
            have hlength := rest.length_edges_eq_length_atoms_add_one
            omega
          simp only [edges, atoms, List.getElem_cons_zero, List.getElem_cons_succ,
            edges_get_zero rest hzero, transitions, List.mem_cons, true_or]
      | succ index =>
          have hrest : index < rest.atoms.length := by simpa using hatom
          have hrestLower : index < rest.edges.length := by simpa using hlower
          have hrestUpper : index + 1 < rest.edges.length := by simpa using hupper
          simpa only [edges, atoms, List.getElem_cons_succ, transitions,
            List.mem_cons] using Or.inr
              (ih index hrest hrestLower hrestUpper)

/-- At an actual atom-list index, the two adjacent actual edge-list entries
are serial at that atom, in the original bottom-to-top direction. -/
theorem toy_serialAt_get {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (index : Fin walk.atoms.length) :
    M.SerialAt (walk.atoms.get index)
      (walk.edges.get ⟨index.val, by
        have hlength := walk.length_edges_eq_length_atoms_add_one
        omega⟩)
      (walk.edges.get ⟨index.val + 1, by
        have hlength := walk.length_edges_eq_length_atoms_add_one
        omega⟩) := by
  apply walk.serialAt_of_mem_transitions
  exact get_transition_mem walk index.val index.isLt _ _

end Boltzmann.Molecule.RawIncidence.LineTraversal
