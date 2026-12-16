module

public import Boltzmann.Molecule.AllLineAtomPrefixLinePath
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState

/-!
# Exact original bottom phases on every actual prefix line

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5--3.6,
7.3(1) and 8.1(3), with Remark 7.4(1), printed pages 26--27,
64--65 and 67--68. The actual all-line raw prefix keeps every original
line, and its literal associated-state restriction reads exactly the
original bottom phase of that SAME line at its actual chosen bottom end.

For an intersecting line, descendant closure supplies a genuine original
prefix FROM the original bottom. Its actual transported walk exhausts
the target atom fiber. Target orientation, acyclicity and empty-edge
arity force a genuine bottom boundary, and actual end uniqueness
identifies the chosen target bottom with the named original bottom.
For a nonintersecting line, the complete target ownership fiber identifies
its bottom with the synthetic empty edge, which reads the original phase.

No bottom alignment, phase identity, regular contact, chronological
selection, time order or sign condition is assumed. Original empty lines,
an empty selected atom set and all original line identities are retained.
There is no volume, initial-link weight, shortened layer, history oracle,
prescribed-dynamics or physical-indicator claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- On an intersecting original line, its original bottom edge genuinely
meets the selection and its exact retained name IS the actual target
bottom. Both the retention proof and the bottom identity are derived. -/
theorem allLineAtomPrefixRawIncidence_bottomEndOf_intersecting
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line) :
    ∃ retained : EdgeMeetsAtomSubmolecule data selected
        (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1,
      ((data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds.bottomEndOf
        line).1 =
        data.allLineAtomPrefixEdgeEquivIdentity selected
          (.inl ⟨(hWF.linePathWellFormed.lineEnds.bottomEndOf line).1, retained⟩) := by
  let raw := data.allLineAtomPrefixRawIncidence selected
  let path := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  obtain ⟨_, _, walk, _, _, _, atomFiber, edgeFiber⟩ :=
    hWF.linePathWellFormed.exists_descendantClosed_linePrefix selected hclosed line intersects
  have selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected :=
    fun atom member ↦ ((atomFiber atom).mp member).1
  have incomingMeets : EdgeMeetsAtomSubmolecule data selected
      (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1 :=
    ((edgeFiber _).mp walk.incoming_mem_edges).2
  obtain ⟨target, _, targetAtoms, _, _⟩ :=
    data.exists_allLineAtomPrefixTraversal hWF selected walk selectedAtoms
  have targetOwner : raw.lineOfEdge
      (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms
        (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1) = line := by
    dsimp only [raw]
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets
      selected walk selectedAtoms _ incomingMeets,
      data.allLineAtomPrefixRawIncidence_lineOfEdge_naming]
    exact hWF.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf line
  have targetComplete : ∀ atom : raw.Atom, raw.AtomOnLine atom line →
      atom ∈ target.atoms := by
    intro namedAtom onLine
    obtain ⟨atom, rfl⟩ :=
      (data.allLineAtomPrefixAtomEquivIdentity selected).surjective namedAtom
    have originalOnLine :=
      (data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff
        selected atom line).mp onLine
    rw [targetAtoms]
    exact List.mem_map.mpr
      ⟨atom.1, (atomFiber atom.1).mpr ⟨atom.2, originalOnLine⟩,
        data.allLineAtomPrefixTraversalAtomMap_of_mem
          selected walk selectedAtoms atom.1 atom.2⟩
  have orientation := data.allLineAtomPrefixRawIncidence_bondOrientationWellFormed
    selected hWF.bondOrientation
  have acyclic := data.allLineAtomPrefixRawIncidence_parentAcyclic selected hWF.parentAcyclic
  have arity := data.allLineAtomPrefixRawIncidence_arityWellFormed hWF selected
  have bottom := (target.boundary_endFacts_of_acyclic_atom_coverage
    orientation acyclic arity.2.2.1 line targetOwner targetComplete).1
  have lowerEq : data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms
      (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1 =
        (path.lineEnds.bottomEndOf line).1 :=
    (path.lineEnds.existsUnique_bottomEnd line).unique
      ⟨bottom, targetOwner⟩
      ⟨(path.lineEnds.bottomEndOf line).2, path.lineEnds.lineOfEdge_bottomEndOf line⟩
  exact ⟨incomingMeets, lowerEq.symm.trans
    (data.allLineAtomPrefixTraversalEdgeMap_of_meets
      selected walk selectedAtoms _ incomingMeets)⟩

/-- The actual restricted phase at each actual chosen target bottom is
the original bottom phase of the same original line, including all empty
and nonintersecting lines, with arbitrary original real atom times. -/
theorem allLineAtomPrefixRealAssociatedState_bottomEndOf
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (line : data.incidence.Line) :
    (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
        ((data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds.bottomEndOf
          line).1 =
      state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1 := by
  by_cases intersects : data.incidence.LineIntersectsAtomSet selected line
  · obtain ⟨retained, bottom⟩ :=
      data.allLineAtomPrefixRawIncidence_bottomEndOf_intersecting
        hWF selected hclosed line intersects
    rw [bottom]
    exact data.allLineAtomPrefixRealAssociatedState_retained hWF selected state
      ⟨(hWF.linePathWellFormed.lineEnds.bottomEndOf line).1, retained⟩
  · let path := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
    have bottom : (path.lineEnds.bottomEndOf line).1 =
        data.allLineAtomPrefixEdgeEquivIdentity selected (.inr ⟨line, intersects⟩) :=
      (data.allLineAtomPrefixRawIncidence_nonintersectingLine_fiber
        selected line intersects _).mp (path.lineEnds.lineOfEdge_bottomEndOf line)
    rw [bottom]
    exact data.allLineAtomPrefixRealAssociatedState_synthetic
      hWF selected state ⟨line, intersects⟩

end

end Boltzmann.Molecule.MoleculeData
