module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixTraversalCoverage
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixEdgeArity
public import Boltzmann.Molecule.LineTraversalBoundaryEnds
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives

/-!
# Proved line paths of the actual all-particle prescribed prefix

Vacant lines have their exact one-empty-edge fiber. Every other line has
the genuine exhaustive named traversal already constructed from source
ports. Complete atom coverage and reflected source parent acyclicity make
its two boundaries genuine nonempty ends. The resulting exact alternatives
construct unique ends and the full LinePathWellFormed certificate.

Only original line-path and parent-acyclicity laws are assumed. Neither
target path nor target acyclicity nor physical realization is assumed.
Layers, initial links and actual incoming trajectory pieces remain separate.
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

/-- Actual empty and exhaustive nonempty path alternatives, with boundary
end forms proved using original parent acyclicity and complete atom coverage. -/
theorem traversalAlternatives
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (line : (incidence data completed).Line) :
    (∃ edge : (incidence data completed).Edge,
      (incidence data completed).edgeForm edge = .emptyEnd ∧
        (incidence data completed).edgesOfLine line = {edge}) ∨
    (∃ (lower upper : (incidence data completed).Edge) (start : (incidence data completed).Atom)
        (walk : (incidence data completed).LineTraversal lower start upper),
      (incidence data completed).IsBottomEnd lower ∧ (incidence data completed).IsTopEnd upper ∧
      (incidence data completed).edgeForm lower ≠ .emptyEnd ∧
      (incidence data completed).edgeForm upper ≠ .emptyEnd ∧
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
      walk.edges.toFinset = (incidence data completed).edgesOfLine line) := by
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · exact Or.inl ⟨edgeNaming data completed (.inr ⟨line, vacant⟩),
      edgeForm_vacant (data := data) (completed := completed) ⟨line, vacant⟩,
      edgesOfLine_vacant_eq_singleton (data := data) (completed := completed) ⟨line, vacant⟩⟩
  · push Not at vacant
    obtain ⟨atom, onLine, inside⟩ := vacant
    obtain ⟨lower, upper, start, walk, edgeNodup, atomNodup, coverage, atomFiber⟩ :=
      exists_traversal_covering_fibers parsed hpath line ⟨atom, inside, onLine⟩
    have owner : (incidence data completed).lineOfEdge lower = line := by
      apply ((incidence data completed).mem_edgesOfLine line lower).mp
      rw [← coverage]
      exact List.mem_toFinset.mpr walk.incoming_mem_edges
    have atomsComplete : ∀ atom : (incidence data completed).Atom,
        (incidence data completed).AtomOnLine atom line → atom ∈ walk.atoms := by
      intro atom incident
      obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
      exact (atomFiber retained).mpr ((atomOnLine_naming_iff retained line).mp incident)
    obtain ⟨bottomEnd, topEnd, lowerNonempty, upperNonempty⟩ :=
      walk.boundary_endFacts_of_acyclic_atom_coverage
        (bondOrientationWellFormed hpath.bondOrientation) (parentAcyclic acyclic)
        (emptyEndsHaveNoPorts hpath.emptyEndArity) line owner atomsComplete
    exact Or.inr ⟨lower, upper, start, walk, bottomEnd, topEnd, lowerNonempty, upperNonempty,
      edgeNodup, atomNodup, coverage⟩

/-- The actual all-particle parsed prefix satisfies the original full
line-path certificate, with source line paths and parent acyclicity explicit. -/
theorem linePathWellFormed
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic) :
    (incidence data completed).LinePathWellFormed :=
  (incidence data completed).linePathWellFormed_of_traversalAlternatives
    (bondOrientationWellFormed hpath.bondOrientation)
    (nonemptyEndsHaveOnePort parsed hpath.bondOrientation hpath.nonemptyEndArity)
    (emptyEndsHaveNoPorts hpath.emptyEndArity) (traversalAlternatives parsed hpath acyclic)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
