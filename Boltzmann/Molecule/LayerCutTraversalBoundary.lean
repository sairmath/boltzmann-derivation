module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.LayerTraversalRestriction

/-!
# Actual cut end selectors name the specified source layer boundaries

A specified original same-layer subtraversal with complete original atom
coverage transports to a genuine actual cut traversal. Every actual cut
atom on the owner line reflects to that source atom coverage. The proved
raw parent acyclicity therefore makes its boundaries genuine nonempty
ends, and the actual unique-end selectors identify those precise edges.

The full-traversal wrapper derives the original atom coverage from the
literal layer filter. It does not replace the chosen source traversal or
assume its target boundary names, end forms, or target well-formedness.
Source: Definitions 3.1, 3.18 and 3.19, printed pages 25--32, and the merge
following (5.87)--(5.88), pages 57--58, of locked arXiv:2408.07818v3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Complete ORIGINAL layer-atom coverage of the specified source walk
determines both actual cut end selectors as its exact retained boundaries. -/
theorem layerCutTraversalBoundary_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper)
    (edgeNodup : walk.edges.Nodup) (atomNodup : walk.atoms.Nodup)
    (owner : data.incidence.lineOfEdge lower = line.1)
    (atomFiber : ∀ atom : data.incidence.Atom, atom ∈ walk.atoms ↔
      atom ∈ data.layers.atomsAt layer ∧ data.incidence.AtomOnLine atom line.1) :
    ∃ lowerRetained upperRetained : data.LayerIncidentEdge layer,
      lowerRetained.1 = lower ∧ upperRetained.1 = upper ∧
      ((data.layerCutRawIncidence_lineEndWellFormed h layer linkCount).bottomEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl lowerRetained) ∧
      ((data.layerCutRawIncidence_lineEndWellFormed h layer linkCount).topEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl upperRetained) := by
  have atomsInLayer : ∀ atom ∈ walk.atoms, atom ∈ data.layers.atomsAt layer :=
    fun atom member => ((atomFiber atom).mp member).1
  have edgesMeet := data.traversal_edges_meet_layer_of_atoms layer walk atomsInLayer
  let atomFallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
    ⟨start, atomsInLayer start walk.current_mem_atoms⟩
  let lowerRetained : data.LayerIncidentEdge layer :=
    ⟨lower, edgesMeet lower walk.incoming_mem_edges⟩
  let upperRetained : data.LayerIncidentEdge layer :=
    ⟨upper, edgesMeet upper walk.top_mem_edges⟩
  obtain ⟨target, _, targetAtoms, _, _⟩ :=
    data.exists_layerCutRawTraversal_withFallback h layer linkCount
      atomFallback lowerRetained walk atomsInLayer edgeNodup atomNodup
  have targetOwner : (data.layerCutRawIncidence h layer linkCount).lineOfEdge
      (data.layerCutEdgeNamingExtension layer lowerRetained lower) =
        data.layerCutLineEquivIdentity layer line := by
    rw [data.layerCutEdgeNamingExtension_of_meets layer lowerRetained lower lowerRetained.2,
      data.layerCutRawIncidence_lineOfEdge_naming]
    apply congrArg (data.layerCutLineEquivIdentity layer)
    exact Subtype.ext owner
  have atomsComplete : ∀ atom : (data.layerCutRawIncidence h layer linkCount).Atom,
      (data.layerCutRawIncidence h layer linkCount).AtomOnLine atom
        (data.layerCutLineEquivIdentity layer line) → atom ∈ target.atoms := by
    intro atom incident
    obtain ⟨original, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
    have originalIncident := (data.layerCutRawIncidence_atomOnLine_naming_iff
      h layer linkCount original line).mp incident
    rw [targetAtoms]
    apply List.mem_map.mpr
    exact ⟨original.1, (atomFiber original.1).mpr ⟨original.2, originalIncident⟩,
      data.layerCutAtomNamingExtension_of_mem layer atomFallback original.1 original.2⟩
  obtain ⟨bottomEnd, topEnd, _, _⟩ := target.boundary_endFacts_of_acyclic_atom_coverage
    (data.layerCutRawIncidence_bondOrientationWellFormed h layer linkCount)
    (data.layerCutRawIncidence_parentAcyclic h layer linkCount)
    (data.layerCutRawIncidence_emptyEndsHaveNoPorts h layer linkCount)
    (data.layerCutLineEquivIdentity layer line) targetOwner atomsComplete
  let ends := data.layerCutRawIncidence_lineEndWellFormed h layer linkCount
  have bottomEq : (ends.bottomEndOf (data.layerCutLineEquivIdentity layer line)).1 =
      data.layerCutEdgeNamingExtension layer lowerRetained lower :=
    (ends.existsUnique_bottomEnd _).unique
      ⟨(ends.bottomEndOf _).2, ends.lineOfEdge_bottomEndOf _⟩
      ⟨bottomEnd, targetOwner⟩
  have topEq : (ends.topEndOf (data.layerCutLineEquivIdentity layer line)).1 =
      data.layerCutEdgeNamingExtension layer lowerRetained upper :=
    (ends.existsUnique_topEnd _).unique
      ⟨(ends.topEndOf _).2, ends.lineOfEdge_topEndOf _⟩
      ⟨topEnd, target.lineOfEdge_eq_of_mem_edges targetOwner target.top_mem_edges⟩
  exact ⟨lowerRetained, upperRetained, rfl, rfl,
    bottomEq.trans (data.layerCutEdgeNamingExtension_of_meets
      layer lowerRetained lower lowerRetained.2),
    topEq.trans (data.layerCutEdgeNamingExtension_of_meets
      layer lowerRetained upper upperRetained.2)⟩

/-- For a specified subwalk of the certified full original line, the
literal COMPLETE atom-layer filter supplies all needed original atom
coverage. Both actual cut boundaries name this same subwalk's boundaries. -/
theorem layerCutTraversalBoundary_of_fullTraversal (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) {wholeStart : data.incidence.Atom}
    (whole : data.incidence.LineTraversal (h.lineEndWellFormed.bottomEndOf line.1).1
      wholeStart (h.lineEndWellFormed.topEndOf line.1).1)
    (wholeEdges : whole.edges.toFinset = data.incidence.edgesOfLine line.1)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (segment : data.incidence.LineTraversal lower start upper)
    (segmentAtoms : segment.atoms = whole.atoms.filter
      (fun atom => decide (data.layers.atomLayer atom = layer)))
    (edgeNodup : segment.edges.Nodup) (atomNodup : segment.atoms.Nodup)
    (owner : data.incidence.lineOfEdge lower = line.1) :
    ∃ lowerRetained upperRetained : data.LayerIncidentEdge layer,
      lowerRetained.1 = lower ∧ upperRetained.1 = upper ∧
      ((data.layerCutRawIncidence_lineEndWellFormed h layer linkCount).bottomEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl lowerRetained) ∧
      ((data.layerCutRawIncidence_lineEndWellFormed h layer linkCount).topEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl upperRetained) := by
  apply data.layerCutTraversalBoundary_naming h layer linkCount line
    segment edgeNodup atomNodup owner
  intro atom
  constructor
  · intro member
    refine ⟨?_, segment.atomOnLine_of_mem_atoms owner member⟩
    rw [segmentAtoms] at member
    exact (data.layers.mem_atomsAt layer atom).mpr
      (of_decide_eq_true (List.mem_filter.mp member).2)
  · rintro ⟨member, incident⟩
    have wholeMember : atom ∈ whole.atoms := List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms h.linePathWellFormed line.1
        whole wholeEdges ((data.incidence.mem_atomsOnLine line.1 atom).mpr incident))
    rw [segmentAtoms]
    exact List.mem_filter.mpr
      ⟨wholeMember, decide_eq_true ((data.layers.mem_atomsAt layer atom).mp member)⟩

/-- The actual complete cut molecule uses those SAME endpoint names at
its exact retained-link count; no new boundary data are supplied. -/
theorem layerCutMoleculeTraversalBoundary_of_fullTraversal (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) {wholeStart : data.incidence.Atom}
    (whole : data.incidence.LineTraversal (h.lineEndWellFormed.bottomEndOf line.1).1
      wholeStart (h.lineEndWellFormed.topEndOf line.1).1)
    (wholeEdges : whole.edges.toFinset = data.incidence.edgesOfLine line.1)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (segment : data.incidence.LineTraversal lower start upper)
    (segmentAtoms : segment.atoms = whole.atoms.filter
      (fun atom => decide (data.layers.atomLayer atom = layer)))
    (edgeNodup : segment.edges.Nodup) (atomNodup : segment.atoms.Nodup)
    (owner : data.incidence.lineOfEdge lower = line.1) :
    ∃ lowerRetained upperRetained : data.LayerIncidentEdge layer,
      lowerRetained.1 = lower ∧ upperRetained.1 = upper ∧
      ((data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed.bottomEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl lowerRetained) ∧
      ((data.layerCutMoleculeData_wellFormed h layer).lineEndWellFormed.topEndOf
        (data.layerCutLineEquivIdentity layer line)).1 =
          data.layerCutEdgeEquivIdentity layer (Sum.inl upperRetained) :=
  data.layerCutTraversalBoundary_of_fullTraversal h layer
    (data.layerCutInitialLinkCount layer) line whole wholeEdges segment
    segmentAtoms edgeNodup atomNodup owner

end Boltzmann.Molecule.MoleculeData
