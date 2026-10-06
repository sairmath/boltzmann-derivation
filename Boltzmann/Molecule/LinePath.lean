module

public import Boltzmann.Molecule.Parent

/-!
# Oriented particle-line path certificates

This file implements the path clause of paper Definition 3.1(2). A nonempty
particle line starts with its bottom end at an atom, traverses zero or more
actual parent bonds, and finishes with its top end at an atom. Consecutive
edges are serial at every traversed atom. An empty end is represented by the
separate one-edge line case required by the paper's convention.

The order below is not an arbitrary ordering of an edge fiber. Every recursive
step is witnessed by `ParentVia`, so it follows the parent orientation derived
from the bond's local ports. Exact equality with `edgesOfLine`, together with
no repeated edges or atoms, rules out extra components, branches, and cycles;
mere connectedness is never used.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- An oriented traversal from an incoming bottom-side edge at `atom` to a
fixed final top edge.

The `finish` constructor serially joins the incoming edge to the final top
edge. The `step` constructor serially joins the incoming edge to a bond at the
current child atom, follows that very bond to its parent, and continues there.
-/
inductive LineTraversal (M : RawIncidence) :
    M.Edge → M.Atom → M.Edge → Type where
  | finish {incoming top : M.Edge} {atom : M.Atom}
      (serial : M.SerialAt atom incoming top) :
      M.LineTraversal incoming atom top
  | step {incoming bond top : M.Edge} {child parent : M.Atom}
      (serial : M.SerialAt child incoming bond)
      (parentVia : M.ParentVia bond parent child)
      (rest : M.LineTraversal bond parent top) :
      M.LineTraversal incoming child top

namespace LineTraversal

/-- Edge identities in traversal order, from the bottom end to the top end. -/
@[simp] def edges {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom} :
    M.LineTraversal incoming atom top → List M.Edge
  | .finish _ => [incoming, top]
  | .step _ _ rest => incoming :: rest.edges

/-- Atom identities in traversal order, from child to successive parents. -/
@[simp] def atoms {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom} :
    M.LineTraversal incoming atom top → List M.Atom
  | .finish _ => [atom]
  | .step _ _ rest => atom :: rest.atoms

/-- A nonempty traversal has one more edge than atom. -/
theorem length_edges_eq_length_atoms_add_one {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    walk.edges.length = walk.atoms.length + 1 := by
  induction walk with
  | finish => simp
  | step _ _ rest ih => simp [ih]

/-- The incoming edge is the first edge of a traversal. -/
@[simp] theorem incoming_mem_edges {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) : incoming ∈ walk.edges := by
  cases walk <;> simp

/-- The final top edge occurs in every traversal. -/
@[simp] theorem top_mem_edges {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) : top ∈ walk.edges := by
  induction walk with
  | finish => simp
  | step _ _ rest ih => simp [ih]

/-- The current atom is the first atom of a traversal. -/
@[simp] theorem current_mem_atoms {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) : atom ∈ walk.atoms := by
  cases walk <;> simp

/-- The atom list of a traversal starts with its indexed current atom. -/
theorem exists_atoms_tail {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    ∃ tail : List M.Atom, walk.atoms = atom :: tail := by
  cases walk with
  | finish => exact ⟨[], rfl⟩
  | step _ _ rest => exact ⟨rest.atoms, rfl⟩

/-- Consecutive atoms in a traversal follow the paper's child-to-parent
relation. Thus the list order is derived from actual parent bonds. -/
theorem atoms_isChain_child {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    walk.atoms.IsChain M.Child := by
  induction walk with
  | finish => simp
  | @step incoming bond top child parent serial parentVia rest ih =>
      rcases rest.exists_atoms_tail with ⟨tail, htail⟩
      rw [htail] at ih
      change List.IsChain M.Child (child :: rest.atoms)
      rw [htail]
      exact List.IsChain.cons_cons ⟨bond, parentVia⟩ ih

/-- Seriality propagates the owner of the incoming edge to every edge in a
traversal. -/
theorem lineOfEdge_eq_of_mem_edges {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) {line : M.Line}
    (howner : M.lineOfEdge incoming = line) {edge : M.Edge}
    (hedge : edge ∈ walk.edges) : M.lineOfEdge edge = line := by
  induction walk with
  | @finish incoming top atom serial =>
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hedge
      rcases hedge with rfl | rfl
      · exact howner
      · exact serial.2.2.symm.trans howner
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [edges, List.mem_cons] at hedge
      rcases hedge with rfl | hmem
      · exact howner
      · exact ih (serial.2.2.symm.trans howner) hmem

/-- Every recursive traversal step is an actual parent step. -/
theorem parent_of_step {M : RawIncidence}
    {incoming bond top : M.Edge} {child parent : M.Atom}
    (_serial : M.SerialAt child incoming bond)
    (parentVia : M.ParentVia bond parent child)
    (_rest : M.LineTraversal bond parent top) : M.Parent parent child := by
  exact ⟨bond, parentVia⟩

end LineTraversal

/-- The source-exact path alternatives for one particle-line identity.

In the empty alternative, the complete owned edge fiber is the single empty
end. In the nonempty alternative, the traversal begins at the certified
bottom end, finishes at the certified top end, visits no edge or atom twice,
and contains exactly the edges owned by the line.
-/
def FormsOrientedLinePath (M : RawIncidence) (ends : M.LineEndWellFormed)
    (line : M.Line) : Prop :=
  let bottom := (ends.bottomEndOf line).1
  let top := (ends.topEndOf line).1
  (M.edgeForm bottom = .emptyEnd ∧ M.edgesOfLine line = {bottom}) ∨
    (M.edgeForm bottom ≠ .emptyEnd ∧
      M.edgeForm top ≠ .emptyEnd ∧
      ∃ (startAtom : M.Atom)
          (walk : M.LineTraversal bottom startAtom top),
        walk.edges.Nodup ∧
          walk.atoms.Nodup ∧
          walk.edges.toFinset = M.edgesOfLine line)

/-- The particle-line path certificate.

Bond orientation and end arities make the edge incidences exact. The line-end
certificate supplies the unique endpoints, and `formsPath` certifies the full
owned edge fiber as one oriented traversal. Atom valence, global parent
acyclicity, and layer compatibility remain separate certificates.
-/
structure LinePathWellFormed (M : RawIncidence) : Prop where
  bondOrientation : M.BondOrientationWellFormed
  nonemptyEndArity : M.NonemptyEndsHaveOnePort
  emptyEndArity : M.EmptyEndsHaveNoPorts
  lineEnds : M.LineEndWellFormed
  formsPath : ∀ line : M.Line, M.FormsOrientedLinePath lineEnds line

/-- Every certified line satisfies exactly one of the source-facing empty or
nonempty path descriptions. -/
theorem LinePathWellFormed.formsOrientedLinePath {M : RawIncidence}
    (h : M.LinePathWellFormed) (line : M.Line) :
    M.FormsOrientedLinePath h.lineEnds line :=
  h.formsPath line

/-- If the bottom endpoint is empty, the line owns exactly that one edge. -/
theorem LinePathWellFormed.edgesOfLine_eq_singleton_of_bottom_emptyEnd
    {M : RawIncidence} (h : M.LinePathWellFormed) (line : M.Line)
    (hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd) :
    M.edgesOfLine line = {(h.lineEnds.bottomEndOf line).1} := by
  rcases h.formsPath line with hEmpty | hNonempty
  · exact hEmpty.2
  · exact False.elim (hNonempty.1 hempty)

/-- A nonempty line has an explicit nodup parent traversal whose edge set is
exactly its ownership fiber. -/
theorem LinePathWellFormed.exists_traversal_of_bottom_not_emptyEnd
    {M : RawIncidence} (h : M.LinePathWellFormed) (line : M.Line)
    (hnonempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 ≠ .emptyEnd) :
    M.edgeForm (h.lineEnds.topEndOf line).1 ≠ .emptyEnd ∧
      ∃ (startAtom : M.Atom)
          (walk : M.LineTraversal (h.lineEnds.bottomEndOf line).1 startAtom
            (h.lineEnds.topEndOf line).1),
        walk.edges.Nodup ∧
          walk.atoms.Nodup ∧
          walk.edges.toFinset = M.edgesOfLine line := by
  rcases h.formsPath line with hEmpty | hNonempty
  · exact False.elim (hnonempty hEmpty.1)
  · exact hNonempty.2

/-- The empty-line convention also identifies the certified top endpoint with
the single owned empty edge. -/
theorem LinePathWellFormed.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd
    {M : RawIncidence} (h : M.LinePathWellFormed) (line : M.Line)
    (hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd) :
    (h.lineEnds.topEndOf line).1 = (h.lineEnds.bottomEndOf line).1 := by
  exact (h.lineEnds.bottomEndOf_eq_topEndOf_of_emptyEnd line hempty).symm

end RawIncidence

end Boltzmann.Molecule
