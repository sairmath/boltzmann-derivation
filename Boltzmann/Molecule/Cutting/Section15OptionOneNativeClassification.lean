module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryCounts

/-!
# Actual native classification for both Option 1 directions

Source: Definition 9.4, Remark 9.5 and Proposition 15.10(1).
The complete normalized Option 1 inventory keeps the literal original
reader at every occurrence, including inner and final residuals. Its
emitted leaves are elementary with no B or 44 shape; residuals really
have no native components. These facts are derived from the original
executor, not supplied as output assumptions. Four leaves are Bad;
the other component positions are Good or Normal on any chosen support.
This is the explicit full/native-connected/NoTwo branch, not the whole
of Proposition 15.10 or a finite partition of all source data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

private theorem not_shape_of_count_zero (P : RawIncidence → Prop)
    (outputs : List MoleculeData) (zero : section15ActualOutputCount P outputs = 0)
    (output : MoleculeData) (member : output ∈ outputs) : ¬ P output.incidence := by
  intro shape
  have filtered : output ∈ outputs.filter (fun data => decide (P data.incidence)) :=
    List.mem_filter.mpr ⟨member, by simpa using shape⟩
  have empty : outputs.filter (fun data => decide (P data.incidence)) = [] :=
    List.length_eq_zero_iff.mp zero
  rw [empty] at filtered
  exact List.not_mem_nil filtered

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (native : Subsingleton data.incidence.MoleculeComponent)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (direction : Section15SweepDirection) (d : ℕ)

/-- Original emitted shapes or genuine empty components for each literal
leaf of the constructed qualified inventory, in either direction. -/
theorem section15OptionOneQualifiedNative_shapes :
    let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
      w nonempty connected direction d
    ∀ output ∈ inventory.outputs,
      (output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      IsEmpty output.1.1.incidence.MoleculeComponent := by
  dsimp only
  let normalized := match direction with
    | .up => data.incidence.section15NormalizeTransversal w
    | .down => data.incidence.section15NormalizeTransversalBelow w
  let result := data.section15MaintrOptionOneExecution wf allC normalized direction
  have shapes := data.section15MaintrOptionOne_normalized_counts_of_noTwo wf allC orientation full noTwo
    (data.section15OptionOne_native_bond_preconnected wf allC native) w nonempty connected direction
  have residuals := data.section15Residual_optionOne wf allC normalized nonempty direction
  have perm := data.section15OptionOneNativeOutputs_data_perm wf allC normalized direction d
  intro output member
  have actual : output.1.1 ∈ result.outputs ++ result.sweepRemainders ++ [result.remainder] :=
    perm.mem_iff.mp (List.mem_map.mpr ⟨output, member, rfl⟩)
  rcases List.mem_append.mp actual with earlier | final
  · rcases List.mem_append.mp earlier with emitted | residual
    · exact Or.inl ⟨shapes.elementary _ emitted,
        not_shape_of_count_zero _ _ shapes.thirtyThreeB_eq_zero _ emitted,
        not_shape_of_count_zero _ _ shapes.fortyFour_eq_zero _ emitted⟩
    · exact Or.inr (residuals.1 _ residual)
  · exact Or.inr (List.mem_singleton.mp final ▸ residuals.2)

/-- Definition 9.4 classification on the same actual component and exact
strict reader prefix used by the native counting functions. -/
theorem section15OptionOneQualifiedNative_classified (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
      w nonempty connected direction d
    ∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Bad (inventory.outputs.get entry.1) := by
  dsimp only
  let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
    w nonempty connected direction d
  intro entry
  have component := inventory.component_native entry
  have shapes := data.section15OptionOneQualifiedNative_shapes wf allC full noTwo native orientation
    w nonempty connected direction d (inventory.outputs.get entry.1) (List.get_mem _ _)
  rcases shapes with shaped | empty
  · by_cases four : (inventory.outputs.get entry.1).1.1.incidence.PieceIsFour Finset.univ Finset.univ
    · exact Or.inr (Or.inr ⟨component, Or.inl four⟩)
    · rcases Section15NativeOutput.good_or_normal_of_elementary_without_exceptional
        epsilon support (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)
        component shaped.1 four shaped.2.1 shaped.2.2 with good | normal
      · exact Or.inl good
      · exact Or.inr (Or.inl normal)
  · exact (empty.false entry.2).elim

end
end Boltzmann.Molecule.MoleculeData
