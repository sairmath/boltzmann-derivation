module

public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes
public import Boltzmann.Molecule.Cutting.Section15NativeCounts

/-!
# Native classification of the complete actual repaired A-trace

Source: Definition 9.4, Remark 9.5 and Proposition 15.1. Original
elementary records with no B or 44 transport these exclusions through
the constructed repair blocks. Each actual native component is therefore
Good, Normal or independently Bad. The prior list is the literal earlier
native output prefix, and the terminal component-empty leaf is retained;
it contributes no component positions and is not falsely classified.

This theorem consumes the proved repair relation and type-qualified
inventory, not an assumed final output classification. Full-source,
NoTwo and no-empty requirements remain explicit in the separate source
construction producing this inventory and its actual cut tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Every actual component of the exact complete repaired reader list
has a source native classification. Good and Bad are not made disjoint;
in particular a Four is Bad even when its good test also holds. -/
theorem Section15RepairedABlocks.native_classification {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {records blocks}
    (repaired : source.incidence.Section15RepairedABlocks d epsilon support [] records blocks)
    (elementary : ∀ record ∈ records,
      source.incidence.PieceIsElementary record.1 record.2)
    (excluded : ∀ record ∈ records,
      ¬ source.incidence.PieceIsThirtyThreeB record.1 record.2 ∧
      ¬ source.incidence.PieceIsFortyFour record.1 record.2)
    (inventory : Section15QualifiedNativeInventory source d)
    (terminal : ToyCutReadOutput source.incidence d)
    (sequence : inventory.outputs.map Sigma.fst = blocks.flatten ++ [terminal])
    (terminalEmpty : IsEmpty terminal.1.incidence.MoleculeComponent) :
    ∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Bad (inventory.outputs.get entry.1) := by
  intro entry
  have member : (inventory.outputs.get entry.1).1 ∈ blocks.flatten ++ [terminal] := by
    rw [← sequence]
    exact List.mem_map.mpr ⟨inventory.outputs.get entry.1, List.get_mem _ _, rfl⟩
  rcases List.mem_append.mp member with emitted | final
  · have native := inventory.component_native entry
    have shape := repaired.elementary elementary _ emitted
    have exceptions := repaired.no_exceptional excluded _ emitted
    by_cases four : (inventory.outputs.get entry.1).1.1.incidence.PieceIsFour Finset.univ Finset.univ
    · exact Or.inr (Or.inr ⟨native, Or.inl four⟩)
    · rcases Section15NativeOutput.good_or_normal_of_elementary_without_exceptional
        epsilon support (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)
        native shape four exceptions.1 exceptions.2 with good | normal
      · exact Or.inl good
      · exact Or.inr (Or.inl normal)
  · have same := List.mem_singleton.mp final
    have empty : IsEmpty (inventory.outputs.get entry.1).1.1.incidence.MoleculeComponent := by
      rw [same]
      exact terminalEmpty
    exact (empty.false entry.2).elim

end
end Boltzmann.Molecule.RawIncidence
