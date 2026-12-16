module

public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix
public import Boltzmann.Molecule.AllLineAtomPrefixTraversal

/-!
# Complete actual traversal fibers of every original prefix line

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c),(2),(5),
3.5--3.6 and 8.1(3), printed pages 25--27 and 67--68. The actual
descendant-closed source prefix transports to a genuine raw target walk.
Both its edge ownership fiber and its atom-on-line fiber are COMPLETE,
through the original retained ports and the exact finite naming maps.

Every original line is retained. A line meeting no selected atom has its
single actual synthetic empty edge; a line meeting selected atoms has the
genuine transported nodup traversal. The synthetic case in the reverse
edge-coverage proof is ruled out by the actual selected-atom witness,
not by a cardinality comparison or a supplied target path certificate.

No target end status or line-path well-formedness is concluded here.
Parent acyclicity, bond orientation and arity supply those subsequent
boundary obligations. No layer, lifespan, initial-link endpoint, omitted
fixed-end preservation, history oracle or prescribed dynamics is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The actual retained atom is on exactly its original particle lines.
Both directions use a literal retained original port, without a target
path or atom-coverage premise. -/
theorem allLineAtomPrefixRawIncidence_atomOnLine_naming_iff (data : MoleculeData)
    (selected : AtomSubmolecule data) (atom : RetainedSubmoleculeAtom data selected)
    (line : data.incidence.Line) :
    (data.allLineAtomPrefixRawIncidence selected).AtomOnLine
        (data.allLineAtomPrefixAtomEquivIdentity selected atom) line ↔
      data.incidence.AtomOnLine atom.1 line := by
  rw [RawIncidence.atomOnLine_iff, RawIncidence.atomOnLine_iff]
  constructor
  · rintro ⟨rawPort, atomEq, ownerEq⟩
    obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective rawPort
    rw [data.allLineAtomPrefixRawIncidence_portAtom_naming] at atomEq
    rw [data.allLineAtomPrefixRawIncidence_portEdge_naming,
      data.allLineAtomPrefixRawIncidence_lineOfEdge_naming] at ownerEq
    exact ⟨port.1,
      congrArg Subtype.val ((data.allLineAtomPrefixAtomEquivIdentity selected).injective atomEq),
      ownerEq⟩
  · rintro ⟨port, atomEq, ownerEq⟩
    have retained : data.incidence.portAtom port ∈ selected := by
      rw [atomEq]
      exact atom.2
    let source : RetainedSubmoleculePort data selected := ⟨port, retained⟩
    refine ⟨data.allLineAtomPrefixPortEquivIdentity selected source, ?_, ?_⟩
    · rw [data.allLineAtomPrefixRawIncidence_portAtom_naming]
      apply congrArg (data.allLineAtomPrefixAtomEquivIdentity selected)
      exact Subtype.ext atomEq
    · rw [data.allLineAtomPrefixRawIncidence_portEdge_naming,
        data.allLineAtomPrefixRawIncidence_lineOfEdge_naming]
      exact ownerEq

/-- An actual intersecting original line has a genuine target traversal
with exact COMPLETE edge and atom ownership fibers. Its boundaries are
not assumed to have target end form. -/
theorem exists_allLineAtomPrefixRawTraversal_covering_fibers (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line) :
    ∃ (lower upper : (data.allLineAtomPrefixRawIncidence selected).Edge)
        (start : (data.allLineAtomPrefixRawIncidence selected).Atom)
        (target : (data.allLineAtomPrefixRawIncidence selected).LineTraversal lower start upper),
      (data.allLineAtomPrefixRawIncidence selected).lineOfEdge lower = line ∧
        target.edges.Nodup ∧ target.atoms.Nodup ∧
        target.edges.toFinset = (data.allLineAtomPrefixRawIncidence selected).edgesOfLine line ∧
        (∀ atom : (data.allLineAtomPrefixRawIncidence selected).Atom,
          atom ∈ target.atoms ↔ (data.allLineAtomPrefixRawIncidence selected).AtomOnLine atom line) := by
  obtain ⟨start, upper, walk, edgeNodup, atomNodup, _, atomFiber, edgeFiber⟩ :=
    hWF.linePathWellFormed.exists_descendantClosed_linePrefix selected hclosed line intersects
  have selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected :=
    fun atom member ↦ ((atomFiber atom).mp member).1
  obtain ⟨target, targetEdges, targetAtoms, targetEdgeNodup, targetAtomNodup⟩ :=
    data.exists_allLineAtomPrefixTraversal hWF selected walk selectedAtoms
  have coverage : target.edges.toFinset =
      (data.allLineAtomPrefixRawIncidence selected).edgesOfLine line := by
    ext namedEdge
    rw [List.mem_toFinset, (data.allLineAtomPrefixRawIncidence selected).mem_edgesOfLine]
    constructor
    · intro member
      rw [targetEdges] at member
      obtain ⟨edge, edgeMem, namedEq⟩ := List.mem_map.mp member
      have edgeData := (edgeFiber edge).mp edgeMem
      rw [← namedEq, data.allLineAtomPrefixTraversalEdgeMap_of_meets
        selected walk selectedAtoms edge edgeData.2,
        data.allLineAtomPrefixRawIncidence_lineOfEdge_naming]
      exact edgeData.1
    · intro namedOwner
      obtain ⟨sourceEdge, namedEq⟩ :=
        (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective namedEdge
      rw [← namedEq, data.allLineAtomPrefixRawIncidence_lineOfEdge_naming] at namedOwner
      cases sourceEdge with
      | inl retained =>
          have originalOwner : data.incidence.lineOfEdge retained.1 = line := namedOwner
          have edgeMem := (edgeFiber retained.1).mpr ⟨originalOwner, retained.2⟩
          rw [targetEdges]
          apply List.mem_map.mpr
          refine ⟨retained.1, edgeMem, ?_⟩
          exact (data.allLineAtomPrefixTraversalEdgeMap_of_meets
            selected walk selectedAtoms retained.1 retained.2).trans namedEq
      | inr empty =>
          have originalOwner : empty.1 = line := namedOwner
          exact False.elim (empty.2 (originalOwner.symm ▸ intersects))
  refine ⟨_, _, _, target, ?_, targetEdgeNodup edgeNodup,
    targetAtomNodup atomNodup, coverage, ?_⟩
  · apply ((data.allLineAtomPrefixRawIncidence selected).mem_edgesOfLine line _).mp
    rw [← coverage]
    exact List.mem_toFinset.mpr target.incoming_mem_edges
  · intro namedAtom
    obtain ⟨atom, rfl⟩ := (data.allLineAtomPrefixAtomEquivIdentity selected).surjective namedAtom
    rw [targetAtoms, data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff]
    constructor
    · intro member
      obtain ⟨sourceAtom, sourceMem, namedEq⟩ := List.mem_map.mp member
      have sourceData := (atomFiber sourceAtom).mp sourceMem
      rw [data.allLineAtomPrefixTraversalAtomMap_of_mem
        selected walk selectedAtoms sourceAtom sourceData.1] at namedEq
      have sourceEq : sourceAtom = atom.1 :=
        congrArg Subtype.val ((data.allLineAtomPrefixAtomEquivIdentity selected).injective namedEq)
      exact sourceEq ▸ sourceData.2
    · intro onLine
      exact List.mem_map.mpr ⟨atom.1, (atomFiber atom.1).mpr ⟨atom.2, onLine⟩,
        data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms atom.1 atom.2⟩

/-- Every ORIGINAL line has either its single actual synthetic empty edge
or a genuine nodup traversal with both complete target ownership fibers.
The alternatives retain lines even when the selected atom set is empty. -/
theorem allLineAtomPrefixRawIncidence_traversalCoverage (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line) :
    (∃ edge : (data.allLineAtomPrefixRawIncidence selected).Edge,
      (data.allLineAtomPrefixRawIncidence selected).edgeForm edge = .emptyEnd ∧
        (data.allLineAtomPrefixRawIncidence selected).edgesOfLine line = {edge}) ∨
    (∃ (lower upper : (data.allLineAtomPrefixRawIncidence selected).Edge)
        (start : (data.allLineAtomPrefixRawIncidence selected).Atom)
        (target : (data.allLineAtomPrefixRawIncidence selected).LineTraversal lower start upper),
      (data.allLineAtomPrefixRawIncidence selected).lineOfEdge lower = line ∧
        target.edges.Nodup ∧ target.atoms.Nodup ∧
        target.edges.toFinset = (data.allLineAtomPrefixRawIncidence selected).edgesOfLine line ∧
        (∀ atom : (data.allLineAtomPrefixRawIncidence selected).Atom,
          atom ∈ target.atoms ↔ (data.allLineAtomPrefixRawIncidence selected).AtomOnLine atom line)) := by
  by_cases intersects : data.incidence.LineIntersectsAtomSet selected line
  · exact Or.inr (data.exists_allLineAtomPrefixRawTraversal_covering_fibers
      hWF selected hclosed line intersects)
  · apply Or.inl
    refine ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inr ⟨line, intersects⟩), ?_, ?_⟩
    · rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
      rfl
    · ext edge
      rw [(data.allLineAtomPrefixRawIncidence selected).mem_edgesOfLine, Finset.mem_singleton]
      exact data.allLineAtomPrefixRawIncidence_nonintersectingLine_fiber selected line intersects edge

end

end Boltzmann.Molecule.MoleculeData
