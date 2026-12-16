module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Actual singleton layer data of the temporal cut

The physical bounds retain the selected original layer index. Every
actual cut atom and line start lies in that sole physical layer. A line
has the local root sentinel exactly when its decoded original line
crosses the selected layer; all other lines finish in the sole physical
layer. Both stored layer laws and the complete local carriers are proved.

The raw initial-link count remains arbitrary. No target initial-link
endpoint data, full target molecule, source representative qualification,
or reverse gluing correspondence is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The singleton physical interval keeps the actual original layer number. -/
def layerCutBounds (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : LayerBounds where
  ellLo := layer.1
  ellHi := layer.1
  nonempty := Nat.le_refl _

@[simp] theorem layerCutBounds_ellLo (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    (data.layerCutBounds layer).ellLo = layer.1 := rfl

@[simp] theorem layerCutBounds_ellHi (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    (data.layerCutBounds layer).ellHi = layer.1 := rfl

/-- The sole actual physical layer, not the root sentinel. -/
def layerCutSoleLayer (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : AtomLayer (data.layerCutBounds layer) :=
  ⟨layer.1, by simp [layerCutBounds]⟩

@[simp] theorem layerCutSoleLayer_val (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    (data.layerCutSoleLayer layer).1 = layer.1 := rfl

/-- Actual layer assignment on the fixed raw cut incidence: local roots are
precisely the decoded original crossing lines. -/
def layerCutLayerData (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    LayerData (data.layerCutRawIncidence h layer linkCount) where
  bounds := data.layerCutBounds layer
  atomLayer _ := data.layerCutSoleLayer layer
  startLayer _ := data.layerCutSoleLayer layer
  finishLayer line :=
    if data.layers.LineCrossesAt ((data.layerCutLineEquivIdentity layer).symm line).1 layer then
      .rootSentinel
    else .physical (data.layerCutSoleLayer layer)

/-- The actual stored bounds are exactly the singleton original physical interval. -/
@[simp] theorem layerCutLayerData_bounds (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutLayerData h layer linkCount).bounds =
      data.layerCutBounds layer := rfl

/-- Every named retained atom lies at the actual sole physical layer. -/
@[simp] theorem layerCutLayerData_atomLayer_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    (data.layerCutLayerData h layer linkCount).atomLayer
        (data.layerCutAtomEquivIdentity layer atom) = data.layerCutSoleLayer layer := rfl

/-- Every named original occurring line starts in the sole local physical layer. -/
@[simp] theorem layerCutLayerData_startLayer_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) :
    (data.layerCutLayerData h layer linkCount).startLayer
        (data.layerCutLineEquivIdentity layer line) = data.layerCutSoleLayer layer := rfl

/-- The stored finish is the local root sentinel exactly in the original
crossing case, otherwise the sole physical layer; naming is explicit. -/
@[simp] theorem layerCutLayerData_finishLayer_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) :
    (data.layerCutLayerData h layer linkCount).finishLayer
        (data.layerCutLineEquivIdentity layer line) =
      if data.layers.LineCrossesAt line.1 layer then FinishLayer.rootSentinel
      else FinishLayer.physical (data.layerCutSoleLayer layer) := by
  simp only [layerCutLayerData, data.layerCutLineEquivIdentity_symm_apply]

/-- Both actual layer well-formedness fields hold on the singleton physical interval. -/
theorem layerCutLayerData_wellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutLayerData h layer linkCount).WellFormed where
  parentLayersMonotone := by
    intro parent child relation
    exact Nat.le_refl _
  atomsWithinLifespans := by
    intro atom line incidence
    refine ⟨Nat.le_refl _, ?_⟩
    change (if data.layers.LineCrossesAt
        ((data.layerCutLineEquivIdentity layer).symm line).1 layer then FinishLayer.rootSentinel
      else FinishLayer.physical (data.layerCutSoleLayer layer)).Contains
        (data.layerCutSoleLayer layer)
    split <;> simp [FinishLayer.Contains]

/-- Local root status is exactly original crossing, not original global root status. -/
theorem layerCutLayerData_isRootLine_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) :
    (data.layerCutLayerData h layer linkCount).IsRootLine
        (data.layerCutLineEquivIdentity layer line) ↔ data.layers.LineCrossesAt line.1 layer := by
  unfold LayerData.IsRootLine
  rw [data.layerCutLayerData_finishLayer_naming]
  by_cases crossing : data.layers.LineCrossesAt line.1 layer <;> simp [crossing]

/-- Every actual raw cut line occurs in the sole local physical layer. -/
theorem layerCutLayerData_lineOccursAt_soleLayer (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : (data.layerCutRawIncidence h layer linkCount).Line) :
    (data.layerCutLayerData h layer linkCount).LineOccursAt line
      (data.layerCutSoleLayer layer) := by
  refine ⟨Nat.le_refl _, ?_⟩
  change (if data.layers.LineCrossesAt
      ((data.layerCutLineEquivIdentity layer).symm line).1 layer then FinishLayer.rootSentinel
    else FinishLayer.physical (data.layerCutSoleLayer layer)).Contains
      (data.layerCutSoleLayer layer)
  split <;> simp [FinishLayer.Contains]

/-- The complete local occurring-line carrier is the entire actual raw line carrier. -/
theorem layerCutLayerData_linesOccurringAt_soleLayer (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutLayerData h layer linkCount).linesOccurringAt
        (data.layerCutSoleLayer layer) =
      (data.layerCutRawIncidence h layer linkCount).lineFinset := by
  ext line
  simp [data.layerCutLayerData_lineOccursAt_soleLayer h layer linkCount line]

/-- The complete atom set at the sole layer is the entire actual raw atom carrier. -/
theorem layerCutLayerData_atomsAt_soleLayer (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutLayerData h layer linkCount).atomsAt
        (data.layerCutSoleLayer layer) =
      (data.layerCutRawIncidence h layer linkCount).atomFinset := by
  ext atom
  simp only [LayerData.mem_atomsAt, RawIncidence.mem_atomFinset, iff_true]
  rfl

end

end Boltzmann.Molecule.MoleculeData
