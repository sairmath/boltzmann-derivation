module

public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBBasic
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeSource

/-!
# Section 15 DOWN exports: the Option 1 branch has no `{33B}` leaf

Locked arXiv:2408.07818v3: Proposition 15.10(1), estimate (15.7) and the
Option 1 case of Proposition 15.1, equation (15.1), as in the original
module.

`section15OptionOne_exists_native_gain` returns the explicit Option 1 native
inventory `section15OptionOneQualifiedNativeInventory` and native cut tree
`section15OptionOneNativeTree`. For that inventory,
`section15OptionOneQualifiedNative_shapes` proves that every output is
elementary with no `{33B}` and no `{44}` shape, or has no molecule component.

* `section15OptionOne_exists_native_gain_noB`: the same binders, the same
  inventory and tree, the same proof and the same conclusion, plus the last
  conjunct `∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB
  Finset.univ Finset.univ`. The leaves are the outputs of the inventory
  (`section15OptionOneNativeOutputs_forget`); a leaf without molecule
  components is not `{33B}` by `section15ExportNoB_of_isEmpty`.

Nonclaims: the `{33B}` separation, the other Section 15 branches and their
dispatch are not treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **Twin of `section15OptionOne_exists_native_gain` with no `{33B}` leaf**:
the same binders, inventory, tree and conclusion, and no leaf of the tree is
a `{33B}` molecule. -/
theorem section15OptionOne_exists_native_gain_noB (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (native : Subsingleton data.incidence.MoleculeComponent)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (direction : Section15SweepDirection) (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ)
    (profile : data.incidence.Section15WeakTest orientation A → Bool)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (restriction : support ⊆ data.incidence.section15WeakCell orientation d epsilon profile)
    (K : ℝ) (Klarge : 1 ≤ K)
    (rank : (data.incidence.recollisionNumber orientation A : ℝ) ≤ K)
    (large : (section15FinalT d : ℝ) * K ≤
      ((data.incidence.section15WeakMarks orientation profile).card : ℝ)) :
    ∃ (inventory : Section15QualifiedNativeInventory data d)
      (tree : Section15NativeCutTree data.incidence d ⟨data, id⟩),
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
      (((data.incidence.section15WeakMarks orientation profile).card : ℝ) / 10 -
        data.incidence.recollisionNumber orientation A - 1 ≤
          (section15QualifiedNativeGoodCount epsilon support inventory : ℝ)) ∧
      section15QualifiedNativeBadCount inventory ≤ 1 ∧
      initialLinkUpsilon d / 2 ≤
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  let normalized := match direction with
    | .up => data.incidence.section15NormalizeTransversal w
    | .down => data.incidence.section15NormalizeTransversalBelow w
  let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
    w nonempty connected direction d
  let tree := data.section15OptionOneNativeTree wf allC normalized direction d
  have forget : inventory.outputs.map Sigma.fst = tree.leaves :=
    data.section15OptionOneNativeOutputs_forget wf allC normalized direction d
  have shapes := data.section15OptionOneQualifiedNative_shapes wf allC full noTwo native orientation
    w nonempty connected direction d
  have noB : ∀ leaf ∈ tree.leaves,
      ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
    intro leaf member
    rw [← forget] at member
    obtain ⟨output, outputMember, rfl⟩ := List.mem_map.mp member
    exact (shapes output outputMember).elim (fun shaped => shaped.2.1)
      (fun empty => section15ExportNoB_of_isEmpty empty)
  refine ⟨inventory, tree, forget, ?_, ?_, ?_, ?_, ?_, noB⟩
  · exact data.section15OptionOneNativeOutputs_noEmpty wf allC noTwo native normalized nonempty direction d
  · exact data.section15OptionOneQualifiedNative_classified wf allC full noTwo native orientation
      w nonempty connected direction d epsilon support
  · exact data.section15OptionOneQualifiedNative_good_lower wf allC full noTwo native orientation
      w nonempty connected direction d epsilon profile support restriction
  · exact data.section15OptionOneQualifiedNative_bad_le_one wf allC full noTwo native orientation
      w nonempty connected direction d
  · exact data.section15OptionOneQualifiedNative_scale_gain wf allC full noTwo native orientation
      w nonempty connected direction d dimension epsilon profile support restriction K Klarge rank large

end
end Boltzmann.Molecule.MoleculeData
