module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixOrder
public import Boltzmann.Molecule.LineTraversalRestriction
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Actual source paths of a parsed incoming prefix

The retained atom filter of every actual child-to-parent traversal is a
literal initial block. Restricting the genuine source constructors to that
block retains the original bottom edge and the actual last outgoing edge.
Both atom and edge fibers are proved complete by real port witnesses.
No target traversal, end certificate, or physical realization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}
  {labels : NormalizedLineLabeling data.incidence}
  {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}

/-- Any retained atom in an actual upward traversal forces its current
bottommost atom to be retained, by actual parent descent. -/
theorem traversal_current_mem_of_mem_atoms
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    {lower upper : data.incidence.Edge} {start atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper)
    (member : atom ∈ walk.atoms) (inside : atom ∈ completed) : start ∈ completed := by
  induction walk with
  | @finish lower upper current serial =>
      have equal : atom = current := List.mem_singleton.mp member
      exact equal ▸ inside
  | step serial parentVia rest ih =>
      rcases List.mem_cons.mp member with equal | member
      · exact equal ▸ inside
      · exact parsed.descendant_mem (ih member)
          (data.incidence.isDescendant_of_parent ⟨_, parentVia⟩)

private theorem traversal_filter_empty_of_current_not_mem
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper) (outside : start ∉ completed) :
    walk.atoms.filter (fun atom => decide (atom ∈ completed)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro atom member
  have notInside : atom ∉ completed := fun inside =>
    outside (traversal_current_mem_of_mem_atoms parsed walk member inside)
  simpa only [decide_eq_true_eq] using notInside

/-- The literal retained atom filter is an actual prefix, with every
omitted atom in the complementary upper suffix outside the retained set. -/
theorem traversal_filter_prefix
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper) :
    ∃ after : List data.incidence.Atom,
      walk.atoms = walk.atoms.filter (fun atom => decide (atom ∈ completed)) ++ after ∧
      ∀ atom ∈ after, atom ∉ completed := by
  induction walk with
  | @finish lower upper start serial =>
      by_cases inside : start ∈ completed
      · exact ⟨[], by simp [RawIncidence.LineTraversal.atoms, inside], by simp⟩
      · exact ⟨[start], by simp [RawIncidence.LineTraversal.atoms, inside], by simpa⟩
  | @step lower bond upper child parent serial parentVia rest ih =>
      by_cases inside : child ∈ completed
      · obtain ⟨after, split, outside⟩ := ih
        refine ⟨after, ?_, outside⟩
        change child :: rest.atoms =
          (child :: rest.atoms).filter (fun atom => decide (atom ∈ completed)) ++ after
        simpa [inside] using congrArg (List.cons child) split
      · let whole := RawIncidence.LineTraversal.step serial parentVia rest
        have empty := traversal_filter_empty_of_current_not_mem parsed whole inside
        refine ⟨whole.atoms, ?_, ?_⟩
        · change whole.atoms = whole.atoms.filter _ ++ whole.atoms
          rw [empty]
          rfl
        · intro atom member retained
          exact inside (traversal_current_mem_of_mem_atoms parsed whole member retained)

private theorem sourceSubtraversal_mem_edges_iff
    (hpath : data.incidence.LinePathWellFormed) (line : data.incidence.Line)
    {wholeStart : data.incidence.Atom}
    (whole : data.incidence.LineTraversal (hpath.lineEnds.bottomEndOf line).1 wholeStart
      (hpath.lineEnds.topEndOf line).1)
    (wholeEdges : whole.edges.toFinset = data.incidence.edgesOfLine line)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (segment : data.incidence.LineTraversal lower start upper)
    (segmentAtoms : segment.atoms = whole.atoms.filter (fun atom => decide (atom ∈ completed)))
    (owner : data.incidence.lineOfEdge lower = line) (edge : data.incidence.Edge) :
    edge ∈ segment.edges ↔ data.incidence.lineOfEdge edge = line ∧
      EdgeMeetsAtomSubmolecule data completed edge := by
  constructor
  · intro member
    refine ⟨segment.lineOfEdge_eq_of_mem_edges owner member, ?_⟩
    obtain ⟨atom, atomMem, port, atomEq, edgeEq⟩ := segment.exists_atom_port_of_mem_edges member
    rw [segmentAtoms] at atomMem
    exact ⟨port, edgeEq, atomEq ▸ of_decide_eq_true (List.mem_filter.mp atomMem).2⟩
  · rintro ⟨edgeOwner, port, edgeEq, inside⟩
    have onLine : data.incidence.AtomOnLine (data.incidence.portAtom port) line :=
      ⟨port, rfl, (congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner⟩
    have atomMem : data.incidence.portAtom port ∈ whole.atoms := List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms hpath line whole wholeEdges
        ((data.incidence.mem_atomsOnLine line _).mpr onLine))
    have segmentMem : data.incidence.portAtom port ∈ segment.atoms := by
      rw [segmentAtoms]
      exact List.mem_filter.mpr ⟨atomMem, decide_eq_true inside⟩
    have member := segment.portEdge_mem_edges_of_atom_mem hpath owner port segmentMem
      ((congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner)
    simpa only [edgeEq] using member

/-- A line with a retained atom has an actual source prefix traversal
starting at its ORIGINAL bottom end and covering exactly all retained
atoms and all incident retained edges of that literal particle line. -/
theorem exists_sourceTraversal
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (line : data.incidence.Line)
    (intersects : ∃ atom ∈ completed, data.incidence.AtomOnLine atom line) :
    ∃ (upper : data.incidence.Edge) (start : data.incidence.Atom)
        (segment : data.incidence.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start upper),
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧
      data.incidence.lineOfEdge upper = line ∧
      (∀ atom, atom ∈ segment.atoms ↔ atom ∈ completed ∧ data.incidence.AtomOnLine atom line) ∧
      (∀ edge, edge ∈ segment.edges ↔ data.incidence.lineOfEdge edge = line ∧
        EdgeMeetsAtomSubmolecule data completed edge) := by
  obtain ⟨atom, inside, onLine⟩ := intersects
  have nonempty : data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member := (data.incidence.mem_atomsOnLine line atom).mpr onLine
    rw [data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at member
    exact Finset.notMem_empty atom member
  obtain ⟨_, wholeStart, whole, edgeNodup, atomNodup, wholeEdges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have atomMember : atom ∈ whole.atoms := List.mem_toFinset.mp
    (data.incidence.atomsOnLine_subset_traversal_atoms hpath line whole wholeEdges
      ((data.incidence.mem_atomsOnLine line atom).mpr onLine))
  have filterNonempty : whole.atoms.filter (fun atom => decide (atom ∈ completed)) ≠ [] := by
    intro empty
    have member : atom ∈ whole.atoms.filter (fun current => decide (current ∈ completed)) :=
      List.mem_filter.mpr ⟨atomMember, decide_eq_true inside⟩
    rw [empty] at member
    exact List.not_mem_nil member
  obtain ⟨after, split, _outside⟩ := traversal_filter_prefix parsed whole
  obtain ⟨upper, segment, segmentAtoms, segmentEdges⟩ :=
    whole.exists_prefix_of_atoms_eq_append _ after split filterNonempty
  have owner := hpath.lineEnds.lineOfEdge_bottomEndOf line
  refine ⟨upper, wholeStart, segment, ?_, ?_,
    segment.lineOfEdge_eq_of_mem_edges owner segment.top_mem_edges, ?_,
    sourceSubtraversal_mem_edges_iff hpath line whole wholeEdges segment segmentAtoms owner⟩
  · rw [segmentEdges]
    exact edgeNodup.take
  · rw [segmentAtoms]
    exact atomNodup.filter _
  · intro current
    constructor
    · intro member
      refine ⟨?_, segment.atomOnLine_of_mem_atoms owner member⟩
      rw [segmentAtoms] at member
      exact of_decide_eq_true (List.mem_filter.mp member).2
    · rintro ⟨retained, incident⟩
      rw [segmentAtoms]
      refine List.mem_filter.mpr ⟨?_, decide_eq_true retained⟩
      exact List.mem_toFinset.mp
        (data.incidence.atomsOnLine_subset_traversal_atoms hpath line whole wholeEdges
          ((data.incidence.mem_atomsOnLine line current).mpr incident))

end Boltzmann.Molecule.AlexanderPrescribedPrefix
