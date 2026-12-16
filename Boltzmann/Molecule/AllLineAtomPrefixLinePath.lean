module

public import Boltzmann.Molecule.AllLineAtomPrefixValence
public import Boltzmann.Molecule.AllLineAtomPrefixBondOrientation
public import Boltzmann.Molecule.AllLineAtomPrefixTraversalCoverage
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives
public import Boltzmann.Molecule.LineTraversalBoundaryEnds

/-!
# Complete actual particle-line paths of a descendant-closed raw prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(1b)--(2),(5),
3.5 and 8.1(3), printed pages 25--27 and 67--68. Every ORIGINAL
particle line has either its actual single synthetic empty edge or a
genuine transported original prefix with both complete ownership fibers.
Original parent acyclicity reflects to the target; actual side-specific
bond orientation and empty-end arity then force both traversal boundaries
to be genuine nonempty ends. No boundary form or endpoint uniqueness is
assumed. The original complete line-path certificate follows.

This closes ALL raw line-path fields, including empty selected sets and
original atom-free or currently nonintersecting lines. The raw carrier
still has every original line identity. It is not yet a MoleculeData:
layer bounds, lifespans and initial-link endpoints have not been assigned.
In particular no shortened Footnote 6 convention, history-reduction oracle,
prescribed trajectory or Proposition 7.5 is asserted by this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The actual all-line raw prefix has the ENTIRE original particle-line
path certificate. All boundaries, end uniqueness, nodup, ownership,
orientation and edge arities are derived from the original molecule. -/
theorem allLineAtomPrefixRawIncidence_linePathWellFormed
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    (data.allLineAtomPrefixRawIncidence selected).LinePathWellFormed := by
  let raw := data.allLineAtomPrefixRawIncidence selected
  have arity := data.allLineAtomPrefixRawIncidence_arityWellFormed hWF selected
  have orientation := data.allLineAtomPrefixRawIncidence_bondOrientationWellFormed
    selected hWF.bondOrientation
  have acyclic := data.allLineAtomPrefixRawIncidence_parentAcyclic selected hWF.parentAcyclic
  apply raw.linePathWellFormed_of_traversalAlternatives orientation arity.2.1 arity.2.2.1
  intro line
  rcases data.allLineAtomPrefixRawIncidence_traversalCoverage hWF selected hclosed line with
    empty | nonempty
  · exact Or.inl empty
  · obtain ⟨lower, upper, start, walk, owner, edgesNodup, atomsNodup,
      edgeCoverage, atomCoverage⟩ := nonempty
    obtain ⟨bottom, top, lowerNonempty, upperNonempty⟩ :=
      walk.boundary_endFacts_of_acyclic_atom_coverage orientation acyclic arity.2.2.1
        line owner (fun atom onLine ↦ (atomCoverage atom).mpr onLine)
    exact Or.inr ⟨lower, upper, start, walk, bottom, top, lowerNonempty, upperNonempty,
      edgesNodup, atomsNodup, edgeCoverage⟩

end Boltzmann.Molecule.MoleculeData
