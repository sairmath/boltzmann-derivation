module

public import Boltzmann.Molecule.Definition317RelativeLineInterval
public import Boltzmann.Molecule.LineTraversalRestriction
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Source-exact retained segments on every occupied original particle line

The consecutive retained block is a genuine original oriented traversal.
Its atom set is exactly the selected atoms on the original line, and its
edge set is exactly all original edges on that line meeting the selection.
The latter includes both original boundary edges and their actual ports.
No empty line, target initial link, or complete layer-cut isomorphism is
chosen by this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Every original line with a retained port has one actual original
oriented segment exhausting BOTH its selected atoms and all of its retained
incident edges. The two nodup certificates and line ownership are inherited
from the original full traversal. No fragment or boundary is discarded. -/
theorem exists_original_retained_line_segment
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (retainedPort : RetainedSubmoleculePort ambient completed) :
    let line := ambient.incidence.lineOfEdge (ambient.incidence.portEdge retainedPort.1)
    ∃ (lower upper : ambient.incidence.Edge) (start : ambient.incidence.Atom)
        (segment : ambient.incidence.LineTraversal lower start upper),
      segment.atoms.toFinset = completed ∩ ambient.incidence.atomsOnLine line ∧
      segment.edges.toFinset = (ambient.incidence.edgesOfLine line).filter
        (EdgeMeetsAtomSubmolecule ambient completed) ∧
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧
      ambient.incidence.lineOfEdge lower = line ∧ ambient.incidence.lineOfEdge upper = line := by
  let path := relative.submoleculeRealization.ambientWellFormed.linePathWellFormed
  let line := ambient.incidence.lineOfEdge (ambient.incidence.portEdge retainedPort.1)
  have retainedOn : ambient.incidence.portAtom retainedPort.1 ∈ ambient.incidence.atomsOnLine line :=
    (ambient.incidence.mem_atomsOnLine _ _).mpr ⟨retainedPort.1, rfl, rfl⟩
  have bottomNonempty : ambient.incidence.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have impossible := retainedOn
    rw [ambient.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at impossible
    exact Finset.notMem_empty _ impossible
  obtain ⟨topNonempty, originalStart, walk, edgeNodup, atomNodup, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  have topForm : ∃ status,
      ambient.incidence.edgeForm (path.lineEnds.topEndOf line).1 = .nonemptyEnd status := by
    have endMember := ((ambient.incidence.mem_endEdgesOnSide .top _).mp
      (path.lineEnds.topEndOf line).2).1
    rcases (ambient.incidence.mem_endEdges _).mp endMember with free | fixed | empty
    · exact ⟨.free, free⟩
    · exact ⟨.fixed, fixed⟩
    · exact False.elim (topNonempty empty)
  have allAtoms : walk.atoms.toFinset = ambient.incidence.atomsOnLine line :=
    Finset.Subset.antisymm (ambient.incidence.traversal_atoms_subset_atomsOnLine line walk exhaustive)
      (ambient.incidence.atomsOnLine_subset_traversal_atoms path line walk exhaustive)
  obtain ⟨before, kept, after, split, beforeOmitted, allKept, afterOmitted⟩ :=
    relative.retained_atoms_contiguous walk edgeNodup topForm
  have keptSet : kept.toFinset = completed ∩ ambient.incidence.atomsOnLine line := by
    ext atom
    simp only [List.mem_toFinset, Finset.mem_inter]
    constructor
    · intro member
      refine ⟨allKept atom member, ?_⟩
      rw [← allAtoms, List.mem_toFinset, split]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr member)))
    · rintro ⟨selected, onLine⟩
      have inWalk : atom ∈ walk.atoms := by rwa [← allAtoms, List.mem_toFinset] at onLine
      rw [split] at inWalk
      rcases List.mem_append.mp inWalk with initial | final
      · rcases List.mem_append.mp initial with initial | middle
        · exact False.elim (beforeOmitted atom initial selected)
        · exact middle
      · exact False.elim (afterOmitted atom final selected)
  have nonempty : kept ≠ [] := by
    intro empty
    have member : ambient.incidence.portAtom retainedPort.1 ∈ kept.toFinset := by
      rw [keptSet]
      exact Finset.mem_inter.mpr ⟨retainedPort.2, retainedOn⟩
    simp only [empty, List.toFinset_nil, Finset.notMem_empty] at member
  obtain ⟨lower, upper, start, segment, segmentAtoms, segmentEdges, segmentEdgeNodup, segmentAtomNodup⟩ :=
    walk.exists_nodup_restriction_of_atoms_eq_append before kept after split nonempty edgeNodup atomNodup
  have segmentSubset : ∀ edge ∈ segment.edges, edge ∈ walk.edges := by
    intro edge member
    rw [segmentEdges] at member
    exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  have lowerOwner : ambient.incidence.lineOfEdge lower = line :=
    walk.lineOfEdge_eq_of_mem_edges (path.lineEnds.lineOfEdge_bottomEndOf line)
      (segmentSubset lower segment.incoming_mem_edges)
  have upperOwner : ambient.incidence.lineOfEdge upper = line :=
    segment.lineOfEdge_eq_of_mem_edges lowerOwner segment.top_mem_edges
  have atomSet : segment.atoms.toFinset = completed ∩ ambient.incidence.atomsOnLine line := by
    rw [segmentAtoms]
    exact keptSet
  refine ⟨lower, upper, start, segment, atomSet, ?_, segmentEdgeNodup, segmentAtomNodup,
    lowerOwner, upperOwner⟩
  ext edge
  simp only [List.mem_toFinset, Finset.mem_filter, RawIncidence.mem_edgesOfLine]
  constructor
  · intro member
    obtain ⟨atom, atomMember, port, portAtom, portEdge⟩ := segment.exists_atom_port_of_mem_edges member
    have selected : atom ∈ completed := (Finset.mem_inter.mp
      (atomSet ▸ (List.mem_toFinset.mpr atomMember))).1
    exact ⟨segment.lineOfEdge_eq_of_mem_edges lowerOwner member, port, portEdge, portAtom ▸ selected⟩
  · rintro ⟨owner, port, portEdge, selected⟩
    have onLine : ambient.incidence.portAtom port ∈ ambient.incidence.atomsOnLine line :=
      (ambient.incidence.mem_atomsOnLine _ _).mpr ⟨port, rfl, (congrArg ambient.incidence.lineOfEdge portEdge).trans owner⟩
    have atomMember : ambient.incidence.portAtom port ∈ segment.atoms := by
      rw [← List.mem_toFinset, atomSet]
      exact Finset.mem_inter.mpr ⟨selected, onLine⟩
    have edgeMember := segment.portEdge_mem_edges_of_atom_mem path lowerOwner port atomMember
      ((congrArg ambient.incidence.lineOfEdge portEdge).trans owner)
    simpa only [portEdge] using edgeMember

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
