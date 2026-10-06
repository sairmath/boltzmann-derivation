module

public import Boltzmann.Molecule.Cutting.Section15CombinedPairCases
public import Boltzmann.Molecule.Cutting.Section15PrimitiveNativeCounts

/-!
# The positive finite primitive flag gives actual native gain

Source: Proposition 15.1's primitive strong-degeneracy branch. The pair,
its original ends and its uniform strong inequalities are obtained from
the selected original finite profile, not supplied as a goodness premise.
The same combined cell is used by the complete actual native cutting tree
and its independent good/bad component counts. Source fullness, native
connectedness and NoTwo remain explicit qualifications; the other finite
profile branch and the unrestricted proposition are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

theorem section15CombinedCell_primitive_native_gain (data : MoleculeData)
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
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon
            (data.incidence.section15CombinedCell orientation d epsilon profile)
            (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) ∨
          Section15NativeOutput.Normal epsilon
            (data.incidence.section15CombinedCell orientation d epsilon profile)
            (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent ∧
      1 ≤ section15QualifiedNativeGoodCount epsilon
        (data.incidence.section15CombinedCell orientation d epsilon profile) inventory ∧
      section15QualifiedNativeBadCount inventory = 0 ∧
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon
          (data.incidence.section15CombinedCell orientation d epsilon profile) inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ≥ initialLinkUpsilon d / 2 := by
  obtain ⟨a, b, primitive, strong⟩ :=
    data.section15StrongProfile_primitive wf orientation profile.1 selected d epsilon
  have combined : data.Section15StrongDegeneratePair wf d epsilon
      (data.incidence.section15CombinedCell orientation d epsilon profile) a b := by
    obtain ⟨layer, adjacent, ends, restricted⟩ := strong
    exact ⟨layer, adjacent, ends, fun _ member => restricted member.1⟩
  exact ⟨a, b, data.section15Primitive_exists_qualified_native_gain wf allC full noTwo
    connected d epsilon _ primitive combined⟩

end
end Boltzmann.Molecule.MoleculeData
