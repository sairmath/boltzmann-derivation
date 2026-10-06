module

public import Boltzmann.Molecule.LayerCutRawTraversal
public import Boltzmann.Molecule.LayerTraversalRestriction

/-!
# Complete actual target fibers for layer-bearing line traversals

An actual original line meeting the selected atom layer supplies its
complete source subtraversal. Actual retained start and incoming-edge
witnesses supply the naming fallbacks. The genuine finite-named target
walk has exactly the entire target edge ownership fiber and the exact
encoded layer-atom fiber on this original line.

The reverse edge proof decodes the entire target edge carrier. Its
synthetic induced-empty branch contradicts the supplied real layer-atom
witness when its owner is this line. No complete target fiber, target
walk, target end form, unique-end certificate, target well-formedness,
or reverse equation-(5.88) preimage is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every actual layer-bearing line has a genuine finite-named raw walk
with the complete edge ownership fiber and exact encoded atom fiber.
Its boundary edges are not asserted to have target end form here. -/
theorem exists_layerCutRawTraversal_covering_fibers (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer)
    (intersects : data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line.1) :
    ∃ (lower upper : (data.layerCutRawIncidence h layer linkCount).Edge)
        (start : (data.layerCutRawIncidence h layer linkCount).Atom)
        (target : (data.layerCutRawIncidence h layer linkCount).LineTraversal lower start upper),
      target.edges.Nodup ∧ target.atoms.Nodup ∧
      target.edges.toFinset = (data.layerCutRawIncidence h layer linkCount).edgesOfLine
        (data.layerCutLineEquivIdentity layer line) ∧
      (∀ atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer},
        data.layerCutAtomEquivIdentity layer atom ∈ target.atoms ↔
          data.incidence.AtomOnLine atom.1 line.1) := by
  classical
  obtain ⟨lower, upper, start, walk, edgeNodup, atomNodup, _, _, atomFiber, edgeFiber⟩ :=
    data.exists_layerSubtraversal h layer line.1 intersects
  have atomsInLayer : ∀ atom ∈ walk.atoms, atom ∈ data.layers.atomsAt layer :=
    fun atom member => ((atomFiber atom).mp member).1
  have edgesMeet := data.traversal_edges_meet_layer_of_atoms layer walk atomsInLayer
  let atomFallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
    ⟨start, atomsInLayer start walk.current_mem_atoms⟩
  let edgeFallback : data.LayerIncidentEdge layer :=
    ⟨lower, edgesMeet lower walk.incoming_mem_edges⟩
  obtain ⟨target, targetEdges, targetAtoms, targetEdgeNodup, targetAtomNodup⟩ :=
    data.exists_layerCutRawTraversal_withFallback h layer linkCount
      atomFallback edgeFallback walk atomsInLayer edgeNodup atomNodup
  refine ⟨_, _, _, target, targetEdgeNodup, targetAtomNodup, ?_, ?_⟩
  · ext namedEdge
    rw [List.mem_toFinset, (data.layerCutRawIncidence h layer linkCount).mem_edgesOfLine]
    constructor
    · intro member
      rw [targetEdges] at member
      rcases List.mem_map.mp member with ⟨edge, edgeMem, namedEq⟩
      have edgeData := (edgeFiber edge).mp edgeMem
      have exactNaming := data.layerCutEdgeNamingExtension_of_meets
        layer edgeFallback edge edgeData.2
      rw [← namedEq, exactNaming, data.layerCutRawIncidence_lineOfEdge_naming]
      apply congrArg (data.layerCutLineEquivIdentity layer)
      exact Subtype.ext edgeData.1
    · intro namedOwner
      obtain ⟨cutEdge, namedEq⟩ := (data.layerCutEdgeEquivIdentity layer).surjective namedEdge
      rw [← namedEq, data.layerCutRawIncidence_lineOfEdge_naming] at namedOwner
      have cutOwner := (data.layerCutLineEquivIdentity layer).injective namedOwner
      cases cutEdge with
      | inl retained =>
          have originalOwner : data.incidence.lineOfEdge retained.1 = line.1 :=
            congrArg Subtype.val cutOwner
          have edgeMem := (edgeFiber retained.1).mpr ⟨originalOwner, retained.2⟩
          rw [targetEdges]
          apply List.mem_map.mpr
          refine ⟨retained.1, edgeMem, ?_⟩
          exact (data.layerCutEdgeNamingExtension_of_meets
            layer edgeFallback retained.1 retained.2).trans namedEq
      | inr empty =>
          have originalOwner : empty.1 = line.1 := congrArg Subtype.val cutOwner
          exact False.elim (empty.2.2 (originalOwner.symm ▸ intersects))
  · intro atom
    rw [targetAtoms]
    constructor
    · intro member
      rcases List.mem_map.mp member with ⟨sourceAtom, sourceMem, namedEq⟩
      have sourceData := (atomFiber sourceAtom).mp sourceMem
      rw [data.layerCutAtomNamingExtension_of_mem
        layer atomFallback sourceAtom sourceData.1] at namedEq
      have sourceEq : sourceAtom = atom.1 :=
        congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).injective namedEq)
      exact sourceEq ▸ sourceData.2
    · intro onLine
      apply List.mem_map.mpr
      refine ⟨atom.1, (atomFiber atom.1).mpr ⟨atom.2, onLine⟩, ?_⟩
      exact data.layerCutAtomNamingExtension_of_mem layer atomFallback atom.1 atom.2

end Boltzmann.Molecule.MoleculeData
