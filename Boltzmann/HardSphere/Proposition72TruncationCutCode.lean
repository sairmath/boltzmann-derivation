module

public import Boltzmann.Molecule.Section10.RealScaleTruncationSource
public import Boltzmann.HardSphere.Proposition72BoundedLayerCode

/-!
# Actual truncation cuts enter the existing complete finite layer code

Lower-layer clause B charges induced empty lines to actual crossing lines.
The original exceptional-top condition supplies exactly the same charge
there: every induced empty line is an original root. No top clause B or D
is assumed. The existing bounded presentation reader, atom/rank transport,
complete incidence decoder and empty-edge bijection are reused unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10
noncomputable section

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)

include source

/-- The original source charges every induced empty line to a crossing,
using its separate lower-layer and exceptional-top clauses literally. -/
theorem proposition72TruncationInducedEmpty_crosses
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.incidence.Line)
    (empty : M.data.IsInducedEmptyLineAt layer line) :
    line ∈ M.data.layers.linesCrossingAt layer := by
  by_cases before : layer.1 < ell.1
  · exact M.data.crossesAt_of_isInducedEmptyLineAt M.wellFormed layer
      (source.roots layer before) line empty
  · have top : layer = M.data.layers.bounds.top := by
      apply Subtype.ext
      have upper := layer.le_upper
      have highest := source.highest
      change layer.1 = M.data.layers.bounds.ellHi
      omega
    subst layer
    exact (M.data.layers.mem_linesCrossingAt _ _).mpr
      ((M.data.layers.lineCrossesAt_top_iff_isRootLine line).mpr (source.topConnected.2 line empty))

private def emptyLineEmbedding (layer : AtomLayer M.data.layers.bounds) :
    M.data.LayerEmptyEdge layer ↪ M.data.ExactLayerCrossingLine layer where
  toFun line := ⟨line.1, proposition72TruncationInducedEmpty_crosses source layer line.1 line.2⟩
  inj' _ _ same := Subtype.ext
    (congrArg (fun line : M.data.ExactLayerCrossingLine layer => line.1) same)

/-- The actual cut's complete empty-edge count is bounded by the ORIGINAL
Definition-7.1 crossing number, including at the exceptional top. -/
theorem proposition72TruncationActualEmptyCount_le_crossing
    (layer : AtomLayer M.data.layers.bounds) :
    Fintype.card (Proposition72EmptyEdge (M.layerCut layer)) ≤ M.layerCrossingNumber layer := by
  calc
    _ = Fintype.card (M.data.LayerEmptyEdge layer) :=
      (Fintype.card_congr (proposition72ActualCutEmptyEdgeEquiv M layer)).symm
    _ ≤ Fintype.card (M.data.ExactLayerCrossingLine layer) :=
      Fintype.card_le_of_injective _ (emptyLineEmbedding source layer).injective
    _ = M.layerCrossingNumber layer := Fintype.card_coe _

/-- Read the actual exceptional or lower cut into the EXISTING complete
finite carrier at its unchanged original atom/rank/crossing profile. -/
def proposition72TruncationActualBoundedLayerCode
    (layer : AtomLayer M.data.layers.bounds) (P : ℕ)
    (lines : (M.data.layers.linesOccurringAt layer).card ≤ P) :
    Proposition72BoundedLayerCode (M.data.layers.atomsAt layer).card
      (M.layerRecollisionNumber layer).toNat (M.layerCrossingNumber layer) P :=
  proposition72BoundedLayerCodeOfPresentation (proposition72ActualCutPresentation M layer)
    _ _ _ P (proposition72ActualCutIncidenceCode_atoms M layer)
    (proposition72ActualCutIncidenceCode_extra M layer)
    (proposition72TruncationActualEmptyCount_le_crossing source layer)
    (by
      change Fintype.card (M.data.ExactLayerLine layer) ≤ P
      simpa only [Fintype.card_coe] using lines)

/-- The actual reader preserves the entire existing cut incidence code,
including all C/O ports, true bonds, nonempty ends and empty-line slots. -/
theorem proposition72TruncationActualBoundedLayerCode_readback
    (layer : AtomLayer M.data.layers.bounds) (P : ℕ)
    (lines : (M.data.layers.linesOccurringAt layer).card ≤ P) :
    (proposition72TruncationActualBoundedLayerCode source layer P lines).realized.1 =
      proposition72ActualCutIncidenceCode M layer :=
  proposition72BoundedLayerCodeOfPresentation_readback _ _ _ _ _ _ _ _ _

end
end Boltzmann.HardSphere
