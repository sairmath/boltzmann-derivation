module

public import Boltzmann.Molecule.LayerBearingLineTraversals
public import Boltzmann.Molecule.LineTraversalRestriction
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Exact arbitrary-target same-layer source paths

A genuine source subtraversal retaining the full layer-atom filter has
exactly the original edges of its line which meet that layer. Actual
incidences prove both directions. Original same-layer interval blocks
then construct that subtraversal with the exact aligned edge slice.

The arbitrary-target consumer supplies the complete original path from
the original molecule certificate. No target path, complete cut molecule,
or reverse equation-(5.88) preimage is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Exact original retained-edge fiber of a genuine source subwalk whose
atoms are the COMPLETE literal layer filter of the certified full line. -/
theorem layerSubtraversal_mem_edges_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) {wholeStart : data.incidence.Atom}
    (whole : data.incidence.LineTraversal (h.lineEndWellFormed.bottomEndOf line).1
      wholeStart (h.lineEndWellFormed.topEndOf line).1)
    (wholeEdges : whole.edges.toFinset = data.incidence.edgesOfLine line)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (segment : data.incidence.LineTraversal lower start upper)
    (segmentAtoms : segment.atoms =
      whole.atoms.filter (fun atom => decide (data.layers.atomLayer atom = layer)))
    (owner : data.incidence.lineOfEdge lower = line) (edge : data.incidence.Edge) :
    edge ∈ segment.edges ↔ data.incidence.lineOfEdge edge = line ∧
      EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge := by
  constructor
  · intro member
    refine ⟨segment.lineOfEdge_eq_of_mem_edges owner member, ?_⟩
    rcases segment.exists_atom_port_of_mem_edges member with
      ⟨atom, atomMem, port, atomEq, edgeEq⟩
    rw [segmentAtoms] at atomMem
    have layerEq : data.layers.atomLayer atom = layer :=
      of_decide_eq_true (List.mem_filter.mp atomMem).2
    refine ⟨port, edgeEq, ?_⟩
    apply (data.layers.mem_atomsAt layer _).mpr
    simpa only [atomEq] using layerEq
  · rintro ⟨edgeOwner, port, edgeEq, layerMem⟩
    have onLine : data.incidence.AtomOnLine (data.incidence.portAtom port) line :=
      ⟨port, rfl, (congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner⟩
    have atomMem : data.incidence.portAtom port ∈ whole.atoms :=
      List.mem_toFinset.mp
        (data.incidence.atomsOnLine_subset_traversal_atoms h.linePathWellFormed line
          whole wholeEdges ((data.incidence.mem_atomsOnLine line _).mpr onLine))
    have segmentMem : data.incidence.portAtom port ∈ segment.atoms := by
      rw [segmentAtoms]
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨atomMem, (data.layers.mem_atomsAt layer _).mp layerMem⟩
    have member := segment.portEdge_mem_edges_of_atom_mem h.linePathWellFormed
      owner port segmentMem ((congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner)
    simpa only [edgeEq] using member

/-- The literal same-layer filter of an actual full line has a genuine
source subtraversal, exact aligned edge slice, nodup, and COMPLETE retained
edge fiber. The outside atom blocks retain their strict layer bounds. -/
theorem exists_layerSubtraversal_of_fullTraversal (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) {wholeStart : data.incidence.Atom}
    (whole : data.incidence.LineTraversal (h.lineEndWellFormed.bottomEndOf line).1
      wholeStart (h.lineEndWellFormed.topEndOf line).1)
    (edgesNodup : whole.edges.Nodup) (atomsNodup : whole.atoms.Nodup)
    (wholeEdges : whole.edges.toFinset = data.incidence.edgesOfLine line)
    (nonempty : whole.atoms.filter
      (fun atom => decide (data.layers.atomLayer atom = layer)) ≠ []) :
    ∃ (before after : List data.incidence.Atom)
        (lower upper : data.incidence.Edge) (start : data.incidence.Atom)
        (segment : data.incidence.LineTraversal lower start upper),
      whole.atoms = before ++ segment.atoms ++ after ∧
      segment.atoms = whole.atoms.filter
        (fun atom => decide (data.layers.atomLayer atom = layer)) ∧
      segment.edges = (whole.edges.drop before.length).take (segment.atoms.length + 1) ∧
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧
      data.incidence.lineOfEdge lower = line ∧
      (∀ atom ∈ before, (data.layers.atomLayer atom).1 < layer.1) ∧
      (∀ atom ∈ after, layer.1 < (data.layers.atomLayer atom).1) ∧
      (∀ edge : data.incidence.Edge,
        edge ∈ segment.edges ↔ data.incidence.lineOfEdge edge = line ∧
          EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge) := by
  rcases whole.atoms_layerFilter_block data.layers h.parentLayersMonotone layer with
    ⟨before, after, split, beforeBound, afterBound⟩
  rcases whole.exists_nodup_restriction_of_atoms_eq_append before
      (whole.atoms.filter (fun atom => decide (data.layers.atomLayer atom = layer)))
      after split nonempty edgesNodup atomsNodup with
    ⟨lower, upper, start, segment, segmentAtoms, segmentEdges, segmentEdgesNodup,
      segmentAtomsNodup⟩
  have lowerInWhole : lower ∈ whole.edges := by
    apply List.mem_of_mem_drop
    apply List.mem_of_mem_take
    rw [← segmentEdges]
    exact segment.incoming_mem_edges
  have owner : data.incidence.lineOfEdge lower = line :=
    whole.lineOfEdge_eq_of_mem_edges (h.lineEndWellFormed.lineOfEdge_bottomEndOf line)
      lowerInWhole
  refine ⟨before, after, lower, upper, start, segment, ?_, segmentAtoms, ?_,
    segmentEdgesNodup, segmentAtomsNodup, owner, beforeBound, afterBound, ?_⟩
  · simpa only [segmentAtoms] using split
  · simpa only [segmentAtoms] using segmentEdges
  · exact data.layerSubtraversal_mem_edges_iff h layer line whole wholeEdges
      segment segmentAtoms owner

/-- Any actual line meeting a selected physical layer has a genuine
ambient nodup subtraversal covering ALL and ONLY that layer's atoms and
retained original edges of this line. No forward sequence is supplied. -/
theorem exists_layerSubtraversal (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line) :
    ∃ (lower upper : data.incidence.Edge) (start : data.incidence.Atom)
        (segment : data.incidence.LineTraversal lower start upper),
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧
      data.incidence.lineOfEdge lower = line ∧ data.incidence.lineOfEdge upper = line ∧
      (∀ atom : data.incidence.Atom, atom ∈ segment.atoms ↔
        atom ∈ data.layers.atomsAt layer ∧ data.incidence.AtomOnLine atom line) ∧
      (∀ edge : data.incidence.Edge, edge ∈ segment.edges ↔
        data.incidence.lineOfEdge edge = line ∧
          EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge) := by
  obtain ⟨wholeStart, whole, edgesNodup, atomsNodup, wholeEdges, nonempty⟩ :=
    data.exists_traversal_of_layer_intersects h layer line intersects
  obtain ⟨before, after, lower, upper, start, segment, _, segmentAtoms, _,
      segmentEdgesNodup, segmentAtomsNodup, owner, _, _, edgeFiber⟩ :=
    data.exists_layerSubtraversal_of_fullTraversal h layer line whole
      edgesNodup atomsNodup wholeEdges nonempty
  refine ⟨lower, upper, start, segment, segmentEdgesNodup, segmentAtomsNodup,
    owner, segment.lineOfEdge_eq_of_mem_edges owner segment.top_mem_edges, ?_, edgeFiber⟩
  intro atom
  constructor
  · intro member
    refine ⟨?_, segment.atomOnLine_of_mem_atoms owner member⟩
    rw [segmentAtoms] at member
    apply (data.layers.mem_atomsAt layer atom).mpr
    exact of_decide_eq_true (List.mem_filter.mp member).2
  · rintro ⟨layerMem, onLine⟩
    have wholeMem : atom ∈ whole.atoms :=
      List.mem_toFinset.mp
        (data.incidence.atomsOnLine_subset_traversal_atoms h.linePathWellFormed line
          whole wholeEdges ((data.incidence.mem_atomsOnLine line atom).mpr onLine))
    rw [segmentAtoms]
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨wholeMem, (data.layers.mem_atomsAt layer atom).mp layerMem⟩

end Boltzmann.Molecule.MoleculeData
