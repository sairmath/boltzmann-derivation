module

public import Boltzmann.Molecule.Cutting.Section15CombinedPrimitiveSupportGain
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveUpGain
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnGain
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeSource
public import Boltzmann.Molecule.Cutting.Section15TransDnNativeSource
public import Boltzmann.Molecule.Cutting.Section15TransUpNativeSource
public import Boltzmann.Molecule.Cutting.Section15CombinedLongGrowthGain

/-!
# One common conclusion for actual Section 15 cell-wise cutting

Source: Proposition 15.1, Definition 8.16 and Definition 9.4. This is a
name for the actual tree/inventory/classification/gain conclusion. It is
constructed from the existing branch proofs; it is not an external input
or a substituted assumption for Proposition 15.1. Full-source application
and finite splitting must be established separately by the source clients.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

def Section15NativeCellGain (source : MoleculeData) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)) : Prop :=
  ∃ (inventory : Section15QualifiedNativeInventory source d)
    (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
    inventory.outputs.map Sigma.fst = tree.leaves ∧
    (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
    (∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ)

namespace MoleculeData
open RawIncidence

theorem section15CombinedCell_primitive_cell_gain (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (primitive : source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile) :
    Section15NativeCellGain source d epsilon support := by
  obtain ⟨a, b, ops, inventory, _, _, leaves, _, _, restricted⟩ :=
    source.section15CombinedCell_primitive_native_gain_restricted wf allC full noTwo native
      orientation profile primitive d epsilon
  obtain ⟨classification, _, gain⟩ := restricted support contained
  let tree := source.section15PrimitiveNativeTree wf allC a b ops d
  have noEmpty := source.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have invariants := tree.leaves_invariants wf allC noTwo noEmpty
  refine ⟨inventory, tree, leaves.symm, ?_, ?_, gain⟩
  · intro output member
    have actual : output.1 ∈ tree.leaves := by
      rw [leaves]
      exact List.mem_map.mpr ⟨output, member, rfl⟩
    exact (invariants output.1 actual).2.2.2
  · intro entry
    rcases classification entry with good | normal
    · exact Or.inl good
    · exact Or.inr (Or.inl normal)

end MoleculeData
end
end Boltzmann.Molecule
