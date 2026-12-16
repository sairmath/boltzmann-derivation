module

public import Boltzmann.Molecule.Definition73MappedLineTraversalPhasePath
public import Boltzmann.Molecule.Definition73FullTraversalChoiceIndependence
public import Boltzmann.Molecule.AllLineAtomPrefixLinePath

/-!
# The actual prefix line path reads any complete selected source walk

Locked source: arXiv:2408.07818v3, Definitions 3.1(2),(5), 3.5,
7.3(1) and 8.1(3), with Remark 7.4(1), printed pages 26--27,
64--65 and 67--68. A genuine original walk whose atom list is the
entire selected atom fiber of one original line transports to the actual
all-line raw prefix, with its literal restricted phase and time readers.

Complete target atom coverage, actual bond orientation and reflected
parent acyclicity force both transported boundaries to be genuine ends.
The derived target line-end uniqueness identifies them with its actual
chosen bottom and top ends. Full-traversal choice independence then
identifies the actual prefix line path, not merely some supplied path.

The equality is of whole REAL-time phase functions. No target endpoint,
phase alignment, nodup, time order, nonnegative-time, contact regularity,
atom kind, layer assignment, history oracle or prescribed dynamics is
assumed. Nonintersecting original lines remain in the raw carrier but
have no nonempty walk of the form quantified here; their synthetic-empty
reader is a separate result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The actual prefix's chosen line phase path equals any genuine original
walk with exactly the selected atom fiber on that line. All target end
identifications and phase/time alignment are derived, not supplied. -/
theorem allLineAtomPrefixLinePhasePath_eq_of_atom_fiber
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (owner : data.incidence.lineOfEdge incoming = line)
    (atomFiber : ∀ atom : data.incidence.Atom,
      atom ∈ walk.atoms ↔ atom ∈ selected ∧ data.incidence.AtomOnLine atom line)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).definition73LinePhasePath
          line
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 =
      walk.definition73PhasePath state.1 state.2 := by
  let raw := data.allLineAtomPrefixRawIncidence selected
  let path := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  have selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected :=
    fun atom member ↦ ((atomFiber atom).mp member).1
  obtain ⟨target, _, targetAtoms, targetPath⟩ :=
    data.exists_allLineAtomPrefixTraversal_phasePath hWF selected walk selectedAtoms state
  have incomingMeets : EdgeMeetsAtomSubmolecule data selected incoming := by
    obtain ⟨atom, atomMember, port, atAtom, atEdge⟩ :=
      walk.exists_atom_port_of_mem_edges walk.incoming_mem_edges
    refine ⟨port, atEdge, ?_⟩
    rw [atAtom]
    exact selectedAtoms atom atomMember
  have targetOwner : raw.lineOfEdge
      (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms incoming) = line := by
    dsimp only [raw]
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets
      selected walk selectedAtoms incoming incomingMeets,
      data.allLineAtomPrefixRawIncidence_lineOfEdge_naming]
    exact owner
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
  obtain ⟨bottom, topEnd, _, _⟩ :=
    target.boundary_endFacts_of_acyclic_atom_coverage orientation acyclic arity.2.2.1
      line targetOwner targetComplete
  have lowerEq : data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms incoming =
      (path.lineEnds.bottomEndOf line).1 :=
    (path.lineEnds.existsUnique_bottomEnd line).unique
      ⟨bottom, targetOwner⟩
      ⟨(path.lineEnds.bottomEndOf line).2, path.lineEnds.lineOfEdge_bottomEndOf line⟩
  have upperEq : data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms top =
      (path.lineEnds.topEndOf line).1 :=
    (path.lineEnds.existsUnique_topEnd line).unique
      ⟨topEnd, target.lineOfEdge_eq_of_mem_edges targetOwner target.top_mem_edges⟩
      ⟨(path.lineEnds.topEndOf line).2, path.lineEnds.lineOfEdge_topEndOf line⟩
  have actualReader : ∀ {lower upper : raw.Edge} {atom : raw.Atom}
      (actual : raw.LineTraversal lower atom upper),
      lower = (path.lineEnds.bottomEndOf line).1 →
      upper = (path.lineEnds.topEndOf line).1 →
      path.definition73LinePhasePath line restricted.1 restricted.2 =
        actual.definition73PhasePath restricted.1 restricted.2 := by
    intro lower upper atom actual lowerEnd upperEnd
    subst lower
    subst upper
    exact path.definition73LinePhasePath_eq_of_fullTraversal
      line actual restricted.1 restricted.2
  exact (actualReader target lowerEq upperEq).trans targetPath

end

end Boltzmann.Molecule.MoleculeData
