module

public import Boltzmann.Molecule.LayerTraversalIntervals
public import Boltzmann.Molecule.LayerCutEdgeCarriers
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Actual full-line traversals meeting a physical layer

An actual layer-atom witness excludes the original empty-line branch.
The original full path certificate therefore supplies a nodup oriented
traversal with its complete ownership fiber, and the literal layer atom
filter is nonempty. No target molecule or cut path is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- A line meeting the actual selected atom layer has a complete original
oriented traversal whose literal same-layer atom filter is nonempty. -/
theorem exists_traversal_of_layer_intersects (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line) :
    ∃ (start : data.incidence.Atom)
        (walk : data.incidence.LineTraversal (h.lineEndWellFormed.bottomEndOf line).1 start
          (h.lineEndWellFormed.topEndOf line).1),
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
        walk.edges.toFinset = data.incidence.edgesOfLine line ∧
        walk.atoms.filter (fun atom => decide (data.layers.atomLayer atom = layer)) ≠ [] := by
  rcases intersects with ⟨atom, hatomLayer, hatomLine⟩
  have nonempty : data.incidence.edgeForm (h.lineEndWellFormed.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro empty
    have member := (data.incidence.mem_atomsOnLine line atom).mpr hatomLine
    rw [data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd h.linePathWellFormed line empty]
      at member
    exact Finset.notMem_empty atom member
  obtain ⟨_, start, walk, edgeNodup, atomNodup, allEdges⟩ :=
    h.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd line nonempty
  refine ⟨start, walk, edgeNodup, atomNodup, allEdges, ?_⟩
  have atomMember : atom ∈ walk.atoms := List.mem_toFinset.mp
    (data.incidence.atomsOnLine_subset_traversal_atoms h.linePathWellFormed line walk
      allEdges ((data.incidence.mem_atomsOnLine line atom).mpr hatomLine))
  have layerEqual := (data.layers.mem_atomsAt layer atom).mp hatomLayer
  have inFilter : atom ∈ walk.atoms.filter
      (fun current => decide (data.layers.atomLayer current = layer)) := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨atomMember, layerEqual⟩
  intro emptyFilter
  rw [emptyFilter] at inFilter
  exact List.not_mem_nil inFilter

end Boltzmann.Molecule.MoleculeData
