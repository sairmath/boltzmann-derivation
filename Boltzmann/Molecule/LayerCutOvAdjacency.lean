module

public import Boltzmann.Molecule.LayerCutMolecule

/-!
# Exact O-serial adjacency and retained edge witnesses in the actual cut

Original layer incidence produces an actual retained edge, and every
atomic incidence in the cut decodes to that retained branch. Thus an
O-serial step cannot involve a synthetic empty edge. Actual O-serial
adjacency preserves and reflects the original layer-restricted relation,
including both serial directions. No segment orientation, skeleton
equivalence, forest or F qualification is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- An original edge at an actual layer atom belongs to the retained
edge carrier, with the same original identity. -/
theorem layerIncidentEdge_exists_of_edgeAtAtomOnSide
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.Atom) (inLayer : data.layers.atomLayer atom = layer)
    (side : Side) (edge : data.incidence.Edge)
    (incident : data.incidence.EdgeAtAtomOnSide atom side edge) :
    ∃ retained : data.LayerIncidentEdge layer, retained.1 = edge := by
  obtain ⟨port, atAtom, _, atEdge⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff atom side edge).mp incident
  refine ⟨⟨edge, port, atEdge, ?_⟩, rfl⟩
  rw [atAtom]
  exact (data.layers.mem_atomsAt layer atom).mpr inLayer

/-- Every cut edge at an actual atom is a named retained original edge;
the synthetic empty branch has no incident port. -/
theorem layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : (data.layerCutRawIncidence h layer linkCount).Atom)
    (side : Side) (edge : (data.layerCutRawIncidence h layer linkCount).Edge)
    (incident : (data.layerCutRawIncidence h layer linkCount).EdgeAtAtomOnSide
      atom side edge) :
    ∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = edge := by
  obtain ⟨port, _, _, atEdge⟩ :=
    ((data.layerCutRawIncidence h layer linkCount).edgeAtAtomOnSide_iff atom side edge).mp
      incident
  obtain ⟨originalPort, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  rw [data.layerCutRawIncidence_portEdge_naming] at atEdge
  exact ⟨⟨data.incidence.portEdge originalPort.1,
    originalPort.1, rfl, (data.layers.mem_atomsAt layer _).mpr originalPort.2⟩, atEdge⟩

/-- Each endpoint of an original layer O-serial step is genuinely retained. -/
theorem layerOSerialAdjacent_retained
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    {first second : data.incidence.Edge}
    (adjacent : data.LayerOSerialAdjacent layer first second) :
    (∃ retained : data.LayerIncidentEdge layer, retained.1 = first) ∧
      (∃ retained : data.LayerIncidentEdge layer, retained.1 = second) := by
  obtain ⟨atom, inLayer, _, serial | serial⟩ := adjacent
  · exact ⟨data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
      layer atom inLayer .bottom first serial.1,
      data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
        layer atom inLayer .top second serial.2.1⟩
  · exact ⟨data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
      layer atom inLayer .top first serial.2.1,
      data.layerIncidentEdge_exists_of_edgeAtAtomOnSide
        layer atom inLayer .bottom second serial.1⟩

/-- The actual cut's O-serial relation has no endpoint outside the
complete image of retained original layer edges. -/
theorem layerCutMoleculeData_layerOSerialAdjacent_retained
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    {first second : (data.layerCutMoleculeData h layer).incidence.Edge}
    (adjacent : (data.layerCutMoleculeData h layer).LayerOSerialAdjacent
      (data.layerCutSoleLayer layer) first second) :
    (∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = first) ∧
    (∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = second) := by
  obtain ⟨atom, _, _, serial | serial⟩ := adjacent
  · exact ⟨data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
      h layer (data.layerCutInitialLinkCount layer) atom .bottom first serial.1,
      data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
        h layer (data.layerCutInitialLinkCount layer) atom .top second serial.2.1⟩
  · exact ⟨data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
      h layer (data.layerCutInitialLinkCount layer) atom .top first serial.2.1,
      data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
        h layer (data.layerCutInitialLinkCount layer) atom .bottom second serial.1⟩

/-- Both directions of seriality through a retained O-atom agree exactly
with the original relation at the selected physical layer. -/
theorem layerCutMoleculeData_layerOSerialAdjacent_naming_iff
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.LayerIncidentEdge layer) :
    (data.layerCutMoleculeData h layer).LayerOSerialAdjacent
        (data.layerCutSoleLayer layer)
        (data.layerCutEdgeEquivIdentity layer (Sum.inl first))
        (data.layerCutEdgeEquivIdentity layer (Sum.inl second)) ↔
      data.LayerOSerialAdjacent layer first.1 second.1 := by
  constructor
  · rintro ⟨namedAtom, _, kind, serial⟩
    obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective namedAtom
    refine ⟨atom.1, (data.layers.mem_atomsAt layer atom.1).mp atom.2, ?_, ?_⟩
    · exact (data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) atom).symm.trans kind
    · exact serial.imp
        (data.layerCutRawIncidence_serialAt_naming_iff h layer
          (data.layerCutInitialLinkCount layer) atom first second).mp
        (data.layerCutRawIncidence_serialAt_naming_iff h layer
          (data.layerCutInitialLinkCount layer) atom second first).mp
  · rintro ⟨atom, inLayer, kind, serial⟩
    let retained : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
      ⟨atom, (data.layers.mem_atomsAt layer atom).mpr inLayer⟩
    refine ⟨data.layerCutAtomEquivIdentity layer retained, ?_, ?_, ?_⟩
    · exact data.layerCutLayerData_atomLayer_naming h layer
        (data.layerCutInitialLinkCount layer) retained
    · exact (data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) retained).trans kind
    · exact serial.imp
        (data.layerCutRawIncidence_serialAt_naming_iff h layer
          (data.layerCutInitialLinkCount layer) retained first second).mpr
        (data.layerCutRawIncidence_serialAt_naming_iff h layer
          (data.layerCutInitialLinkCount layer) retained second first).mpr

end Boltzmann.Molecule.MoleculeData
