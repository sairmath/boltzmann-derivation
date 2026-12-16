module

public import Boltzmann.Molecule.ActualForestLineIntervals
public import Boltzmann.Molecule.AllLineAtomPrefixLinePath

/-!
# Actual particle-line paths of a connected surviving forest block

Locked arXiv:2408.07818v3, printed92--93, Figure17 and the block
restrictions in the proof of Proposition9.8. Connected forest path
convexity gives one genuine original line interval, not necessarily a
prefix, on each line meeting the selected atoms. Its complete selected
atom and incident-edge fibers transport through the existing raw naming.

Every original line remains present. A nonintersecting line has exactly
its one synthetic empty edge, while an intersecting line has the derived
nodup traversal and both complete target ownership fibers. Actual target
arity, bond orientation and inherited parent acyclicity then force its
two boundaries to be genuine nonempty ends and construct the entire
LinePathWellFormed certificate, including unique ends.

No global descendant closure, target path, boundary form, target molecule
well-formedness or target layer/link condition is supplied. The raw
restriction keeps original line identities, inherited fixed/free flags
and original empty lines. This theorem supplies the line-path component;
it does not identify source kernels or prove a complete analytic forest
estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestBlockLinePath

open Classical MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem exists_named_traversal_covering_fibers
    (data : MoleculeData) (hWF : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line) :
    ∃ (lower upper : (data.allLineAtomPrefixRawIncidence selected).Edge)
        (start : (data.allLineAtomPrefixRawIncidence selected).Atom)
        (target : (data.allLineAtomPrefixRawIncidence selected).LineTraversal lower start upper),
      (data.allLineAtomPrefixRawIncidence selected).lineOfEdge lower = line ∧
        target.edges.Nodup ∧ target.atoms.Nodup ∧
        target.edges.toFinset = (data.allLineAtomPrefixRawIncidence selected).edgesOfLine line ∧
        (∀ atom : (data.allLineAtomPrefixRawIncidence selected).Atom,
          atom ∈ target.atoms ↔
            (data.allLineAtomPrefixRawIncidence selected).AtomOnLine atom line) := by
  obtain ⟨_lower, _upper, _start, walk, edgeNodup, atomNodup,
      _lowerOwner, _upperOwner, atomFiber, edgeFiber⟩ :=
    ActualForestLineIntervals.exists_connected_forest_lineRestriction
      data hWF.linePathWellFormed hWF.parentAcyclic forest selected connected line intersects
  have selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected :=
    fun atom member => ((atomFiber atom).mp member).1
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

/-- The actual raw restriction to any connected forest block has all
line-path fields, including its retained nonintersecting empty lines.
The selected atoms need not be globally descendant-closed. -/
theorem allLineAtomPrefixRawIncidence_linePathWellFormed_of_connected_forest
    (data : MoleculeData) (hWF : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected) :
    (data.allLineAtomPrefixRawIncidence selected).LinePathWellFormed := by
  let raw := data.allLineAtomPrefixRawIncidence selected
  have arity := data.allLineAtomPrefixRawIncidence_arityWellFormed hWF selected
  have orientation := data.allLineAtomPrefixRawIncidence_bondOrientationWellFormed
    selected hWF.bondOrientation
  have acyclic := data.allLineAtomPrefixRawIncidence_parentAcyclic selected hWF.parentAcyclic
  apply raw.linePathWellFormed_of_traversalAlternatives orientation arity.2.1 arity.2.2.1
  intro line
  by_cases intersects : data.incidence.LineIntersectsAtomSet selected line
  · obtain ⟨lower, upper, start, walk, owner, edgesNodup, atomsNodup,
        edgeCoverage, atomCoverage⟩ :=
      exists_named_traversal_covering_fibers data hWF forest selected connected line intersects
    obtain ⟨bottom, top, lowerNonempty, upperNonempty⟩ :=
      walk.boundary_endFacts_of_acyclic_atom_coverage orientation acyclic arity.2.2.1
        line owner (fun atom onLine => (atomCoverage atom).mpr onLine)
    exact Or.inr ⟨lower, upper, start, walk, bottom, top, lowerNonempty, upperNonempty,
      edgesNodup, atomsNodup, edgeCoverage⟩
  · apply Or.inl
    refine ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inr ⟨line, intersects⟩), ?_, ?_⟩
    · rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
      rfl
    · ext edge
      rw [raw.mem_edgesOfLine, Finset.mem_singleton]
      exact data.allLineAtomPrefixRawIncidence_nonintersectingLine_fiber selected line intersects edge

end

end Boltzmann.Molecule.ActualForestBlockLinePath
