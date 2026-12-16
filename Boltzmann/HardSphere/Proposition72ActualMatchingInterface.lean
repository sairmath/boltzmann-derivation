module

public import Boltzmann.HardSphere.Proposition72MatchingGraphCoordinates
public import Boltzmann.HardSphere.LayerCutPushoutRecovery

/-!
# The counted actual matching is the existing cut-sequence interface

The complete selected lower subset is exactly the actual lower-cut root
carrier. The original matching's same-raw-line readback and injective
original labels then identify its partner with the existing equation-(5.88)
interface map. No compatibility square or reconstruction is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- The whole selected lower subset of the actual adjacent matching is
precisely the actual lower cut's root carrier, including empty lines. -/
theorem proposition72ActualAdjacentMatching_lower_iff_root (M : LabeledMolecule)
    (previous current : AtomLayer M.data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1)
    (line : (M.layerCut previous).data.incidence.Line) :
    line ∈ (proposition72ActualAdjacentLayerMatching M.data previous current adjacent).1.1 ↔
      (M.layerCut previous).data.layers.IsRootLine line := by
  constructor
  · intro member
    obtain ⟨crossing, _, same⟩ := Finset.mem_map.mp member
    subst line
    change (M.layerCut previous).data.layers.IsRootLine
      (M.data.layerCutLineEquivIdentity previous
        ((M.data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent crossing).1.1))
    exact (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed previous
      (M.data.layerCutInitialLinkCount previous)
      ((M.data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent crossing).1.1)).mpr
        ((M.data.layers.mem_linesCrossingAt previous crossing.1).mp crossing.2)
  · intro root
    let original := (M.data.layerCutLineEquivIdentity previous).symm line
    have originalCrosses : M.data.layers.LineCrossesAt original.1 previous := by
      apply (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed previous
        (M.data.layerCutInitialLinkCount previous) original).mp
      change (M.layerCut previous).data.layers.IsRootLine
        (M.data.layerCutLineEquivIdentity previous
          ((M.data.layerCutLineEquivIdentity previous).symm line))
      rwa [Equiv.apply_symm_apply]
    let crossing : M.data.ExactLayerCrossingLine previous :=
      ⟨original.1, (M.data.layers.mem_linesCrossingAt previous original.1).mpr originalCrosses⟩
    apply Finset.mem_map.mpr
    refine ⟨crossing, Finset.mem_univ _, ?_⟩
    change M.data.layerCutLineEquivIdentity previous
      ((M.data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent crossing).1.1) = line
    have exactOriginal :
        (M.data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent crossing).1.1 =
          original := Subtype.ext rfl
    rw [exactOriginal]
    exact (M.data.layerCutLineEquivIdentity previous).apply_symm_apply line

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Every existing cut-sequence root is a member of the counted lower
matching subset, retaining exactly its stored raw cut-line identity. -/
def proposition72ActualInterfaceMatchingInput
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine ((layerCutExactRegularSequence parameters ell M representative).pieces current).1.data.layers) :
    (proposition72ActualAdjacentLayerMatching M.data
      (layerCutSourcePhysicalLayer parameters ell M representative current)
      (layerCutSourcePhysicalLayer parameters ell M representative next) adjacent).1.1 :=
  ⟨line.1, (proposition72ActualAdjacentMatching_lower_iff_root M _ _ adjacent line.1).mpr line.2⟩

/-- The counted matching partner is exactly the original source-derived
interface partner used in the existing full reassembly theorem. -/
theorem proposition72ActualMatching_eq_interface
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine ((layerCutExactRegularSequence parameters ell M representative).pieces current).1.data.layers) :
    ((proposition72ActualAdjacentLayerMatching M.data
      (layerCutSourcePhysicalLayer parameters ell M representative current)
      (layerCutSourcePhysicalLayer parameters ell M representative next) adjacent).2.2
        (proposition72ActualInterfaceMatchingInput parameters ell M representative current next adjacent line)).1 =
      ((layerCutExactRegularSequence parameters ell M representative).interfaceLineEquiv
        current next adjacent line).1 := by
  let sequence := layerCutExactRegularSequence parameters ell M representative
  apply (sequence.pieces next).1.labels.injective
  rw [sequence.interfaceLineEquiv_label]
  exact congrArg M.labels (proposition72ActualAdjacentLayerMatching_decode M.data
    (layerCutSourcePhysicalLayer parameters ell M representative current)
    (layerCutSourcePhysicalLayer parameters ell M representative next) adjacent
    (proposition72ActualInterfaceMatchingInput parameters ell M representative current next adjacent line))

end
end Boltzmann.HardSphere
