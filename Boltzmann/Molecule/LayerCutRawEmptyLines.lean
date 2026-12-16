module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Complete actual empty-line fibers in temporal raw incidence

An actual occurring line without an atom in the selected layer has exactly
its own synthetic empty slot in the full literal edge carrier. Decoding
every named raw edge transports this complete ownership fiber to the
actual finite-named raw incidence. The same slot is both the unique bottom
end and the unique top end of this one owner, by the original empty-end
convention, not by an artificial port or an assumed global path.

The source well-formedness certificate and supplied raw link count remain
explicit. No global LineEndWellFormed, FormsOrientedLinePath, completed
target molecule, or existence of any such empty line is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every named raw edge on this actual induced-empty owner is its single
empty slot; the converse also retains that precise original line identity. -/
theorem layerCutRawIncidence_edgesOfLine_of_inducedEmptyLine (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).edgesOfLine
        (data.layerCutLineEquivIdentity layer ⟨line.1, line.2.1⟩) =
      {data.layerCutEdgeEquivIdentity layer (Sum.inr line)} := by
  ext rawEdge
  erw [RawIncidence.mem_edgesOfLine, Finset.mem_singleton]
  obtain ⟨edge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective rawEdge
  erw [data.layerCutRawIncidence_lineOfEdge_naming]
  constructor
  · intro owner
    have literalOwner : (data.layerCutEdgeLine h layer edge).1 = line.1 :=
      congrArg Subtype.val ((data.layerCutLineEquivIdentity layer).injective owner)
    exact congrArg (data.layerCutEdgeEquivIdentity layer)
      (data.layerCutEdge_eq_empty_of_owner h layer line edge literalOwner)
  · intro equal
    have literalEqual := (data.layerCutEdgeEquivIdentity layer).injective equal
    erw [literalEqual]
    rfl

/-- The exact named empty slot has actual emptyEnd form. -/
theorem layerCutRawIncidence_edgeForm_inducedEmpty (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).edgeForm
      (data.layerCutEdgeEquivIdentity layer (Sum.inr line)) = .emptyEnd := by
  rw [data.layerCutRawIncidence_edgeForm_naming]
  rfl

/-- The very same empty slot is a bottom end by the printed empty-end convention. -/
theorem layerCutRawIncidence_isBottomEnd_inducedEmpty (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).IsBottomEnd
      (data.layerCutEdgeEquivIdentity layer (Sum.inr line)) :=
  (data.layerCutRawIncidence h layer linkCount).isBottomEnd_of_emptyEnd
    (data.layerCutRawIncidence_edgeForm_inducedEmpty h layer linkCount line)

/-- The very same empty slot is also a top end; no atomic port is introduced. -/
theorem layerCutRawIncidence_isTopEnd_inducedEmpty (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).IsTopEnd
      (data.layerCutEdgeEquivIdentity layer (Sum.inr line)) :=
  (data.layerCutRawIncidence h layer linkCount).isTopEnd_of_emptyEnd
    (data.layerCutRawIncidence_edgeForm_inducedEmpty h layer linkCount line)

/-- The complete actual bottom-end fiber of this owner is its exact single slot. -/
theorem layerCutRawIncidence_bottomEndsOfLine_of_inducedEmptyLine
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).bottomEndsOfLine
        (data.layerCutLineEquivIdentity layer ⟨line.1, line.2.1⟩) =
      {data.layerCutEdgeEquivIdentity layer (Sum.inr line)} := by
  ext edge
  erw [RawIncidence.mem_bottomEndsOfLine, Finset.mem_singleton]
  constructor
  · rintro ⟨_, owner⟩
    have member := ((data.layerCutRawIncidence h layer linkCount).mem_edgesOfLine
      (data.layerCutLineEquivIdentity layer ⟨line.1, line.2.1⟩) edge).mpr owner
    erw [data.layerCutRawIncidence_edgesOfLine_of_inducedEmptyLine,
      Finset.mem_singleton] at member
    exact member
  · rintro rfl
    refine ⟨data.layerCutRawIncidence_isBottomEnd_inducedEmpty h layer linkCount line, ?_⟩
    erw [data.layerCutRawIncidence_lineOfEdge_naming]
    rfl

/-- The complete actual top-end fiber is the same exact singleton, not merely equinumerous. -/
theorem layerCutRawIncidence_topEndsOfLine_of_inducedEmptyLine
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.LayerEmptyEdge layer) :
    (data.layerCutRawIncidence h layer linkCount).topEndsOfLine
        (data.layerCutLineEquivIdentity layer ⟨line.1, line.2.1⟩) =
      {data.layerCutEdgeEquivIdentity layer (Sum.inr line)} := by
  ext edge
  erw [RawIncidence.mem_topEndsOfLine, Finset.mem_singleton]
  constructor
  · rintro ⟨_, owner⟩
    have member := ((data.layerCutRawIncidence h layer linkCount).mem_edgesOfLine
      (data.layerCutLineEquivIdentity layer ⟨line.1, line.2.1⟩) edge).mpr owner
    erw [data.layerCutRawIncidence_edgesOfLine_of_inducedEmptyLine,
      Finset.mem_singleton] at member
    exact member
  · rintro rfl
    refine ⟨data.layerCutRawIncidence_isTopEnd_inducedEmpty h layer linkCount line, ?_⟩
    erw [data.layerCutRawIncidence_lineOfEdge_naming]
    rfl

end

end Boltzmann.Molecule.MoleculeData
