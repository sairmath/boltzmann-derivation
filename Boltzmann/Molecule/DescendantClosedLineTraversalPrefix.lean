module

public import Boltzmann.Molecule.Submolecule
public import Boltzmann.Molecule.LineTraversalAtomOrder
public import Boltzmann.Molecule.LineTraversalRestriction
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Exact original line prefixes selected by descendant-closed atoms

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5,
3.6(1), 3.17 and 8.1(3), printed pages 26--27, 30 and 67--68.
The literal selected-atom filter of an actual oriented particle-line
traversal is an initial block whenever the selected atom set is closed
under original descendants. This is derived from its actual parent bonds,
not from a supplied list split, numerical layer order or total schedule.

For each original line meeting the selected set, the full line-path
certificate supplies a genuine nodup prefix beginning at its ORIGINAL
bottom end. Its atoms are exactly the selected atoms on that line, and
its edges are exactly the original edges on that line meeting a selected
atom. The final edge is the actual outgoing edge of the last retained
atom; it need not already have end form in the ambient molecule.

No target raw incidence, atom-submolecule realization, finite renaming,
phase alignment, C-only condition, trajectory or prefix layer convention
is assumed. Original lines not meeting the selected set are not deleted
or identified with an occurring-only line carrier: this file constructs
the nonempty branch only, leaving the required single empty edge on EACH
remaining original line for the subsequent all-line raw construction.
No assertion identifies a completed atom set with a history-reduction
oracle, changes Footnote 6, or proves prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence.LineTraversal

/-- The exact selected-atom filter is an initial block of every actual
walk. Only original descendant closure is required; no path certificate,
acyclicity, nodup, layer or supplied prefix decomposition is needed. -/
theorem atoms_filter_isPrefix_of_descendantClosed
    {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (selected : Finset M.Atom)
    (hclosed : ∀ {ancestor descendant : M.Atom}, ancestor ∈ selected →
      M.IsDescendant descendant ancestor → descendant ∈ selected) :
    (walk.atoms.filter (fun atom ↦ decide (atom ∈ selected))).IsPrefix walk.atoms := by
  apply List.prefix_iff_exists_eq_append.mpr
  induction walk with
  | @finish incoming top atom serial =>
      by_cases retained : atom ∈ selected
      · exact ⟨[], by simp [retained]⟩
      · exact ⟨[atom], by simp [retained]⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      by_cases retained : child ∈ selected
      · obtain ⟨after, split⟩ := ih
        refine ⟨after, ?_⟩
        simpa [retained] using congrArg (List.cons child) split
      · have filtered : (child :: rest.atoms).filter
            (fun atom ↦ decide (atom ∈ selected)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro atom member
          have ancestor : M.IsDescendant child atom :=
            (LineTraversal.step serial parentVia rest).isAncestor_start_of_mem_atoms member
          have omitted : atom ∉ selected := fun hatom ↦ retained (hclosed hatom ancestor)
          simp [omitted]
        refine ⟨child :: rest.atoms, ?_⟩
        simp only [atoms, filtered, List.nil_append]

end RawIncidence.LineTraversal

namespace RawIncidence.LinePathWellFormed

/-- Every original line meeting a descendant-closed atom set has a genuine
nodup source prefix from its original bottom end. Both the retained atoms
and the complete retained original edge fiber are proved exactly. Lines
with no selected atom remain separate original lines, outside this branch. -/
theorem exists_descendantClosed_linePrefix
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line) :
    ∃ (start : data.incidence.Atom) (upper : data.incidence.Edge)
        (initial : data.incidence.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start upper),
      initial.edges.Nodup ∧ initial.atoms.Nodup ∧
        data.incidence.lineOfEdge upper = line ∧
        (∀ atom : data.incidence.Atom, atom ∈ initial.atoms ↔
          atom ∈ selected ∧ data.incidence.AtomOnLine atom line) ∧
        (∀ edge : data.incidence.Edge, edge ∈ initial.edges ↔
          data.incidence.lineOfEdge edge = line ∧
            EdgeMeetsAtomSubmolecule data selected edge) := by
  obtain ⟨witness, witnessSelected, witnessOnLine⟩ := intersects
  have nonempty : data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro empty
    have member := (data.incidence.mem_atomsOnLine line witness).mpr witnessOnLine
    rw [data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at member
    exact Finset.notMem_empty witness member
  obtain ⟨_, start, whole, edgesNodup, atomsNodup, allEdges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have allAtoms (atom : data.incidence.Atom)
      (onLine : data.incidence.AtomOnLine atom line) : atom ∈ whole.atoms :=
    List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms hpath line whole allEdges
        ((data.incidence.mem_atomsOnLine line atom).mpr onLine))
  let block := whole.atoms.filter (fun atom ↦ decide (atom ∈ selected))
  have blockNonempty : block ≠ [] := by
    have member : witness ∈ block := by
      simp only [block, List.mem_filter, decide_eq_true_eq]
      exact ⟨allAtoms witness witnessOnLine, witnessSelected⟩
    intro empty
    rw [empty] at member
    exact List.not_mem_nil member
  obtain ⟨after, split⟩ := List.prefix_iff_exists_eq_append.mp
    (whole.atoms_filter_isPrefix_of_descendantClosed selected hclosed)
  obtain ⟨upper, initial, initialAtoms, initialEdges⟩ :=
    whole.exists_prefix_of_atoms_eq_append block after split blockNonempty
  have owner : data.incidence.lineOfEdge (hpath.lineEnds.bottomEndOf line).1 = line :=
    hpath.lineEnds.lineOfEdge_bottomEndOf line
  have initialAtomNodup : initial.atoms.Nodup := by
    rw [initialAtoms]
    exact atomsNodup.filter _
  have initialEdgeNodup : initial.edges.Nodup := by
    rw [initialEdges]
    exact edgesNodup.take
  have atomMembership (atom : data.incidence.Atom) : atom ∈ initial.atoms ↔
      atom ∈ selected ∧ data.incidence.AtomOnLine atom line := by
    constructor
    · intro member
      refine ⟨?_, initial.atomOnLine_of_mem_atoms owner member⟩
      rw [initialAtoms] at member
      exact of_decide_eq_true (List.mem_filter.mp member).2
    · rintro ⟨retained, onLine⟩
      rw [initialAtoms]
      simp only [block, List.mem_filter, decide_eq_true_eq]
      exact ⟨allAtoms atom onLine, retained⟩
  refine ⟨start, upper, initial, initialEdgeNodup, initialAtomNodup,
    initial.lineOfEdge_eq_of_mem_edges owner initial.top_mem_edges, atomMembership, ?_⟩
  intro edge
  constructor
  · intro member
    refine ⟨initial.lineOfEdge_eq_of_mem_edges owner member, ?_⟩
    obtain ⟨atom, atomMem, port, atomEq, edgeEq⟩ :=
      initial.exists_atom_port_of_mem_edges member
    refine ⟨port, edgeEq, ?_⟩
    rw [atomEq]
    exact ((atomMembership atom).mp atomMem).1
  · rintro ⟨edgeOwner, port, edgeEq, retained⟩
    have portOwner : data.incidence.lineOfEdge (data.incidence.portEdge port) = line :=
      (congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner
    have onLine : data.incidence.AtomOnLine (data.incidence.portAtom port) line :=
      ⟨port, rfl, portOwner⟩
    have member := initial.portEdge_mem_edges_of_atom_mem hpath owner port
      ((atomMembership _).mpr ⟨retained, onLine⟩) portOwner
    simpa only [edgeEq] using member

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
