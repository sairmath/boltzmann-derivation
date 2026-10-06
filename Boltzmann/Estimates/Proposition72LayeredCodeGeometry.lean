module

public import Boltzmann.Estimates.Proposition72RealTruncationFiniteLayers
public import Boltzmann.Molecule.Section10.RealScaleErrorSource

/-!
# Common geometry used by the existing complete cut-code recovery

The recovery of a molecule from all of its actual cut codes and adjacent
matching graphs only uses its original layer endpoints and nonempty
particle-line lifespans. Isolate those facts from the stronger regular,
error and truncation source predicates. Both existing sources supply them
on the SAME molecule. No top clause D, truncation trigger, reconstructed
isomorphism or counting conclusion is a field.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Boltzmann.HardSphere
noncomputable section

/-- Exact original endpoints and coverage needed by the cut-code decoder. -/
structure Proposition72LayeredCodeGeometry {L : ℕ}
    (ell : PositiveCumulantLayerIndex L) (M : LabeledMolecule) : Prop where
  lowest : M.data.layers.bounds.ellLo = 1
  highest : M.data.layers.bounds.ellHi = ell.1
  lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan

namespace Proposition72LayeredCodeGeometry
variable {L : ℕ} {ell : PositiveCumulantLayerIndex L} {M : LabeledMolecule}
variable (source : Proposition72LayeredCodeGeometry ell M)

/-- The unchanged physical layer with the same positive numerical index. -/
def physicalLayer (k : PositiveCumulantLayerIndex ell.1) : AtomLayer M.data.layers.bounds :=
  ⟨k.1, by rw [source.lowest, source.highest]; exact k.2⟩

/-- Every original physical layer occurs exactly once. -/
def physicalLayerEquiv : PositiveCumulantLayerIndex ell.1 ≃ AtomLayer M.data.layers.bounds where
  toFun := source.physicalLayer
  invFun layer := ⟨layer.1, Finset.mem_Icc.mpr
    ⟨source.lowest.symm.trans_le layer.lower_le, layer.le_upper.trans_eq source.highest⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The last numerical index is the original top layer. -/
theorem physicalLayer_terminal :
    source.physicalLayer (proposition72LastLayer ell) = M.data.layers.bounds.top :=
  Subtype.ext source.highest.symm

/-- The first numerical index is the original bottom layer. -/
theorem physicalLayer_first :
    source.physicalLayer (proposition72FirstLayer ell) = M.data.layers.bounds.bottom :=
  Subtype.ext source.lowest.symm

end Proposition72LayeredCodeGeometry

/-- Forget only the unused truncation conditions on the original molecule. -/
theorem RealScaleTruncationFClauses.codeGeometry
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M) :
    Proposition72LayeredCodeGeometry ell M :=
  ⟨source.lowest, source.highest, source.lifespans⟩

/-- The original error family supplies the same decoder geometry directly. -/
theorem RealScaleErrorFClauses.codeGeometry
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    Proposition72LayeredCodeGeometry ell M :=
  ⟨source.lowest, source.highest, source.lifespans⟩

/-- Forgetting source clauses leaves each original truncation cut unchanged. -/
theorem RealScaleTruncationFClauses.codeGeometry_physicalLayer
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M)
    (k : PositiveCumulantLayerIndex ell.1) :
    source.codeGeometry.physicalLayer k = source.physicalLayer k := rfl

end
end Boltzmann.Molecule.Section10
