module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessRhoBudget

/-!
# The witness split on the original full real chart

Pull the original-source near cells back through the original full chart.
This is the actual no-cut pre-split used before deletion prefixes in I2,
with the same finite codes and exactly the same case count. The chart image
of each original support cell lies in its actual source witness cell, so
later leaf restrictions inherit the none-cell condition without a new
geometry or clock premise. The operation-word graft remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The actual E split, on the original variables of the legal word. -/
def primitivePortOriginalSplit (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split (Fintype.card (q97PrimitivePortWitness source.molecule.data
    (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)
    (fun code => definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ⁻¹'
      q97PrimitivePortWitnessCell source.molecule.data D
        (q97PrimitivePortWitnessRhoThreshold source constants) code)
    (fun _ => .leaf)

theorem primitive_port_original_split_certified
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants) :
    SplitCertified (primitivePortOriginalSplit input D constants) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    exact q97_primitive_port_witness_cell_partition source.molecule.data D
      (q97PrimitivePortWitnessRhoThreshold source constants)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)
  · intro code
    exact (q97_primitive_port_witness_cell_measurable source.molecule.data D
      (q97PrimitivePortWitnessRhoThreshold source constants) code).preimage
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable

theorem primitive_port_original_split_noCut
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants) :
    NoCut (primitivePortOriginalSplit input D constants) := fun _ => True.intro

/-- The original chart pullback does not add any cases. -/
theorem primitive_port_original_split_cases
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants) :
    (primitivePortOriginalSplit input D constants).subCases =
      (q97PrimitivePortWitnessTree source.molecule.data D
        (q97PrimitivePortWitnessRhoThreshold source constants)).subCases := by
  rw [q97_primitive_port_witness_tree_cases]
  simp only [primitivePortOriginalSplit, OperationTree.subCases,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Codes are the actual original pre-split branches, including the none code. -/
def primitivePortOriginalSplitBranchEquiv
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants) :
    OperationTree.Branch (primitivePortOriginalSplit input D constants) ≃
      Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) where
  toFun branch := match branch with | .split code .leaf => code
  invFun code := .split code .leaf
  left_inv branch := by cases branch with | split code rest => cases rest; rfl
  right_inv _ := rfl

/-- The same original support, and every smaller later leaf restriction,
really lies in the E cell selected before the deletions. -/
theorem primitive_port_original_split_original_image_subset
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (branch : OperationTree.Branch (primitivePortOriginalSplit input D constants))
    (later : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
        (input.support ∩ (OperationTree.P818.Branch.cells branch ∩ later)) ⊆
      q97PrimitivePortWitnessCell source.molecule.data D
        (q97PrimitivePortWitnessRhoThreshold source constants)
        (primitivePortOriginalSplitBranchEquiv input D constants branch) := by
  rintro state ⟨original, ⟨_support, before, _later⟩, rfl⟩
  cases branch with
  | split code rest =>
      cases rest
      exact before.1

end
end Boltzmann.HardSphere.Proposition97Qualified
