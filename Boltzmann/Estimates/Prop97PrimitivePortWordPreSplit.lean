module

public import Boltzmann.Estimates.Prop97PrimitivePortWitnessOriginalSplit
public import Boltzmann.Estimates.Prop97WordRealization

/-!
# Insert the actual primitive-port split before the same original word

The original E cells precede the old certified pre-split. Each branch keeps
the old deletion prefix, target and cutting program. The new original cell
is the actual E chart pullback intersected with the old original cell, and
the leaf count is the product of the actual two finite case counts.

This constructor inserts one E split. It supplies neither a good-count
estimate nor a whole-word gain or case budget. Later refinements restrict
these same original cells, so their none-code certificate stays available.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

private def beforeWord (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)
    (fun code => definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ⁻¹'
      q97PrimitivePortWitnessCell source.molecule.data D
        (q97PrimitivePortWitnessRhoThreshold source constants) code)
    (fun _ => word.preSplit)

private def beforeWordOldBranch (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : (beforeWord input D constants word).Branch → word.preSplit.Branch
  | .split _ branch => branch

private def beforeWordCode (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : (beforeWord input D constants word).Branch →
      Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)
  | .split code _ => code

private theorem beforeWord_certified (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : SplitCertified (beforeWord input D constants word) :=
  ⟨fun state => q97_primitive_port_witness_cell_partition source.molecule.data D
      (q97PrimitivePortWitnessRhoThreshold source constants)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state),
    fun code => (q97_primitive_port_witness_cell_measurable source.molecule.data D
      (q97PrimitivePortWitnessRhoThreshold source constants) code).preimage
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable,
    fun _ => word.preSplit_certified⟩

/-- Insert the original E chart split once and retain every actual old
prefix and cutting tree. -/
def primitivePortWord (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : Word source d where
  preSplit := beforeWord input D constants word
  preSplit_noCut := fun _ => word.preSplit_noCut
  preSplit_certified := beforeWord_certified input D constants word
  target branch := word.target (beforeWordOldBranch input D constants word branch)
  trace branch := word.trace (beforeWordOldBranch input D constants word branch)
  tree branch := word.tree (beforeWordOldBranch input D constants word branch)
  tree_certified branch := word.tree_certified (beforeWordOldBranch input D constants word branch)

/-- The literal old leaf selected after the E code. -/
def primitivePortWordOldLeaf (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) (leaf : Leaf (primitivePortWord input D constants word)) :
    Leaf word :=
  ⟨beforeWordOldBranch input D constants word leaf.1, leaf.2⟩

/-- The literal E code, including its last none code. -/
def primitivePortWordCode (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) (leaf : Leaf (primitivePortWord input D constants word)) :
    Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) :=
  beforeWordCode input D constants word leaf.1

private def leafEquiv (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) : Leaf (primitivePortWord input D constants word) ≃
      Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) × Leaf word where
  toFun leaf := ⟨primitivePortWordCode input D constants word leaf,
    primitivePortWordOldLeaf input D constants word leaf⟩
  invFun pair := ⟨.split pair.1 pair.2.1, pair.2.2⟩
  left_inv leaf := by
    cases leaf with
    | mk first second => cases first; rfl
  right_inv pair := by
    cases pair with
    | mk code leaf => cases leaf; rfl

/-- The same original cell keeps both its actual E test and its old
prefix/tree cell, on the complete original real variables. -/
theorem primitive_port_word_original_cell
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) (leaf : Leaf (primitivePortWord input D constants word)) :
    originalCell input (primitivePortWord input D constants word) leaf =
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ⁻¹'
        q97PrimitivePortWitnessCell source.molecule.data D
          (q97PrimitivePortWitnessRhoThreshold source constants)
          (primitivePortWordCode input D constants word leaf)) ∩
        originalCell input word (primitivePortWordOldLeaf input D constants word leaf) := by
  cases leaf with
  | mk first second =>
      cases first with
      | split code branch => exact Set.inter_assoc _ _ _

/-- The actual source chart image belongs to this leaf's original E cell.
No none-support or phase-success premise is supplied. -/
theorem primitive_port_word_original_image_subset
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) (leaf : Leaf (primitivePortWord input D constants word)) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
        (input.support ∩ originalCell input (primitivePortWord input D constants word) leaf) ⊆
      q97PrimitivePortWitnessCell source.molecule.data D
        (q97PrimitivePortWitnessRhoThreshold source constants)
        (primitivePortWordCode input D constants word leaf) := by
  rintro state ⟨original, ⟨_support, member⟩, rfl⟩
  rw [primitive_port_word_original_cell] at member
  exact member.1

/-- The inserted split multiplies the actual original E and old word
case counts, independently of clocks and support nonemptiness. -/
theorem primitive_port_word_card
    (input : QualifiedSourceInput source family d epsilon)
    (D : source.molecule.data.incidence.SplittingData d) (constants : CombinationConstants)
    (word : Word source d) :
    Fintype.card (Leaf (primitivePortWord input D constants word)) =
      (primitivePortOriginalSplit input D constants).subCases * Fintype.card (Leaf word) := by
  rw [Fintype.card_congr (leafEquiv input D constants word), Fintype.card_prod,
    Fintype.card_fin, primitive_port_original_split_cases, q97_primitive_port_witness_tree_cases]

end
end Boltzmann.HardSphere.Proposition97Qualified
