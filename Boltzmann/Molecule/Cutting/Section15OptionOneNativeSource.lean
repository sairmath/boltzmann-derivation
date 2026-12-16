module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeClassification

/-!
# A source-derived Option 1 native tree and original weighted gain

Source: Proposition 15.10(1), estimate (15.7), and the Option 1 case of
Proposition 15.1, equation (15.1). Both original sweep directions use the
proved normalized executor and its complete chronological native tree.
Every retained reader, native component identity and strict prefix is
shared by classification and the independent Good/Bad counts. The same
single weak cell may be restricted to any smaller support.

No final tree, output classification, Good lower bound or Bad upper bound
is assumed. The original scale T and upsilon are unchanged. This wrapper
keeps the full/native-connected/NoTwo and actual transversal requirements
explicit; it does not construct a finite cell budget, obtain the global
transversal/rank alternatives, or close unrestricted Proposition 15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- A genuine chronological Option 1 tree and its complete native
inventory satisfy classification, the original counts and (15.1) on
the same restricted weak cell, for either original sweep direction. -/
theorem section15OptionOne_exists_native_gain (data : MoleculeData)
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
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) := by
  let normalized := match direction with
    | .up => data.incidence.section15NormalizeTransversal w
    | .down => data.incidence.section15NormalizeTransversalBelow w
  let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
    w nonempty connected direction d
  let tree := data.section15OptionOneNativeTree wf allC normalized direction d
  refine ⟨inventory, tree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact data.section15OptionOneNativeOutputs_forget wf allC normalized direction d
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
