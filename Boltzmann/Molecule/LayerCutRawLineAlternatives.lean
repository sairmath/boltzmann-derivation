module

public import Boltzmann.Molecule.LayerCutRawArity
public import Boltzmann.Molecule.LayerCutRawBondOrientation
public import Boltzmann.Molecule.LayerCutRawTraversalCoverage
public import Boltzmann.Molecule.LayerCutRawEmptyLines
public import Boltzmann.Molecule.LineTraversalBoundaryEnds
public import Boltzmann.Molecule.LayerCutRawParentAcyclic
public import Boltzmann.Molecule.LayerCutRawAtomOnLine

/-!
# Exact path alternatives for every actual temporal raw line

Every actual named line is decoded to its original occurring line. A line
meeting the selected atom layer has the already constructed complete raw
traversal. Exact atom incidence reflection and source-derived raw parent
acyclicity turn its boundaries into genuine nonempty bottom/top ends.
An occurring line without such an atom instead has precisely its own
synthetic empty edge as its entire ownership fiber.

All target alternatives are proved, not supplied as hypotheses. Source
well-formedness, the physical layer and arbitrary link count stay explicit.
No free/fixed end status is overwritten and no full target molecule is
assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every actual temporal raw line has its literal empty/nonempty path
alternative, including complete edge ownership and actual boundary ends. -/
theorem layerCutRawIncidence_traversalAlternatives (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    ∀ line : (data.layerCutRawIncidence h layer linkCount).Line,
      (∃ edge : (data.layerCutRawIncidence h layer linkCount).Edge,
        (data.layerCutRawIncidence h layer linkCount).edgeForm edge = .emptyEnd ∧
        (data.layerCutRawIncidence h layer linkCount).edgesOfLine line = {edge}) ∨
      (∃ (lower upper : (data.layerCutRawIncidence h layer linkCount).Edge)
          (start : (data.layerCutRawIncidence h layer linkCount).Atom)
          (walk : (data.layerCutRawIncidence h layer linkCount).LineTraversal lower start upper),
        (data.layerCutRawIncidence h layer linkCount).IsBottomEnd lower ∧
        (data.layerCutRawIncidence h layer linkCount).IsTopEnd upper ∧
        (data.layerCutRawIncidence h layer linkCount).edgeForm lower ≠ .emptyEnd ∧
        (data.layerCutRawIncidence h layer linkCount).edgeForm upper ≠ .emptyEnd ∧
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧
        walk.edges.toFinset = (data.layerCutRawIncidence h layer linkCount).edgesOfLine line) := by
  classical
  intro namedLine
  obtain ⟨line, rfl⟩ := (data.layerCutLineEquivIdentity layer).surjective namedLine
  by_cases intersects :
      data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line.1
  · obtain ⟨lower, upper, start, walk, edgeNodup, atomNodup, fullEdges, atomFiber⟩ :=
      data.exists_layerCutRawTraversal_covering_fibers h layer linkCount line intersects
    have owner : (data.layerCutRawIncidence h layer linkCount).lineOfEdge lower =
        data.layerCutLineEquivIdentity layer line := by
      apply ((data.layerCutRawIncidence h layer linkCount).mem_edgesOfLine _ lower).mp
      rw [← fullEdges]
      exact List.mem_toFinset.mpr walk.incoming_mem_edges
    have atomsComplete : ∀ atom : (data.layerCutRawIncidence h layer linkCount).Atom,
        (data.layerCutRawIncidence h layer linkCount).AtomOnLine atom
          (data.layerCutLineEquivIdentity layer line) → atom ∈ walk.atoms := by
      intro rawAtom onLine
      obtain ⟨sourceAtom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective rawAtom
      exact (atomFiber sourceAtom).mpr
        ((data.layerCutRawIncidence_atomOnLine_naming_iff
          h layer linkCount sourceAtom line).mp onLine)
    obtain ⟨bottomEnd, topEnd, lowerNonempty, upperNonempty⟩ :=
      walk.boundary_endFacts_of_acyclic_atom_coverage
        (data.layerCutRawIncidence_bondOrientationWellFormed h layer linkCount)
        (data.layerCutRawIncidence_parentAcyclic h layer linkCount)
        (data.layerCutRawIncidence_emptyEndsHaveNoPorts h layer linkCount)
        (data.layerCutLineEquivIdentity layer line) owner atomsComplete
    exact Or.inr ⟨lower, upper, start, walk, bottomEnd, topEnd,
      lowerNonempty, upperNonempty, edgeNodup, atomNodup, fullEdges⟩
  · let empty : data.LayerEmptyEdge layer := ⟨line.1, line.2, intersects⟩
    exact Or.inl ⟨data.layerCutEdgeEquivIdentity layer (Sum.inr empty),
      data.layerCutRawIncidence_edgeForm_inducedEmpty h layer linkCount empty,
      data.layerCutRawIncidence_edgesOfLine_of_inducedEmptyLine h layer linkCount empty⟩

end Boltzmann.Molecule.MoleculeData
