module

public import Boltzmann.Molecule.Cutting.Section15CombinedPrimitiveGain
public import Boltzmann.Molecule.Cutting.Section15NativeSupportRestriction

/-!
# The same actual primitive sequence on every smaller physical support

Source: Proposition 15.1's primitive branch. One actual sequence and its
complete native inventory are chosen from the original combined profile.
They work simultaneously on EVERY subset of that combined cell, including
its intersection with the actual physical support. No parent-time order
on the whole unrestricted profile cell is asserted or used. All exact
readers, native components, initial links and cut-tree leaves are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- Actual primitive cuts are chosen before the smaller support. Normal
pieces that become good are reclassified; native Bad is support-independent. -/
theorem section15CombinedCell_primitive_native_gain_restricted (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15CombinedProfile orientation)
    (selected : data.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ) :
    ∃ a b : data.incidence.Atom,
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
    ∃ inventory : Section15QualifiedNativeInventory data d,
      inventory.outputs = data.section15PrimitiveNativeCompleteOutputs wf allC a b ops d ∧
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      (data.section15PrimitiveNativeTree wf allC a b ops d).leaves =
        inventory.outputs.map Sigma.fst ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent ∧
      section15QualifiedNativeBadCount inventory = 0 ∧
      ∀ support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence),
        support ⊆ data.incidence.section15CombinedCell orientation d epsilon profile →
        (∀ entry : Section15QualifiedNativeComponentPosition inventory,
          Section15NativeOutput.Good epsilon support
              (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) ∨
            Section15NativeOutput.Normal epsilon support
              (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)) ∧
        1 ≤ section15QualifiedNativeGoodCount epsilon support inventory ∧
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ≥ initialLinkUpsilon d / 2 := by
  obtain ⟨a, b, ops, inventory, exactOutputs, exhausted, tree, classified, residual, good, bad, _⟩ :=
    data.section15CombinedCell_primitive_native_gain wf allC full noTwo connected orientation
      profile selected d epsilon
  refine ⟨a, b, ops, inventory, exactOutputs, exhausted, tree, residual, bad, ?_⟩
  intro support restriction
  have goodRestricted := good.trans (section15QualifiedNativeGoodCount_mono epsilon restriction inventory)
  refine ⟨fun entry => Section15NativeOutput.good_or_normal_restrict (classified entry) restriction,
    goodRestricted, ?_⟩
  exact section15QualifiedNative_weighted_gain_of_one_good_no_bad epsilon support inventory
    goodRestricted bad

end
end Boltzmann.Molecule.MoleculeData
