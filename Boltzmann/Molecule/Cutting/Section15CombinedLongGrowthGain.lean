module

public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceCounts
public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceExclusions
public import Boltzmann.Molecule.Cutting.Section15RepairedANativeCounts
public import Boltzmann.Molecule.Cutting.Section15RepairedANativeClassification
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmetic

/-!
# The actual long-growth branch gives original native good/bad gain

Source: Proposition 15.1 case (1), page 186. The actual closure chain
constructs its original cutting records and exact A/Four counts. Each
A-record is then repaired inside the same selected combined cell, and
the original weighted bound holds for genuine native components of the
resulting actual cut tree, not for shape counts or an assumed inventory.

The original source fullness, NoTwo, native connectedness and ordered
physical support remain explicit qualifications. This endpoint does not
assert the unrestricted proposition, the other final cases, the finite
subcase budget, or the exact-root bridge. Every actual component of this
same output inventory is classified Good, Normal or independently Bad.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_long_growth_native_gain (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    {n : source.incidence.Atom} {A : Finset source.incidence.Atom}
    {added : List source.incidence.Atom}
    {steps : List (Finset source.incidence.Atom × Finset source.incidence.Atom × List source.incidence.Atom)}
    (growth : source.incidence.Section15OneBondGrowth orientation {n} added A)
    (w : source.incidence.Section15TransversalWitness A)
    (chain : source.incidence.Section15ClosureGrowth orientation A steps Finset.univ)
    (d : ℕ) (dimension : 2 ≤ d) (long : section15FinalD d ≤ steps.length)
    (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a) :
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
      section15FinalD d ≤ section15QualifiedNativeGoodCount epsilon support inventory ∧
      section15QualifiedNativeBadCount inventory = 1 ∧
      initialLinkUpsilon d / 2 ≤
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) := by
  have noEmpty := source.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native n
  obtain ⟨m, active, plan, trace, shapes, _, many, one⟩ :=
    source.section15GrowthOriginalExtraction_exists_long wf allC full noTwo growth w chain d dimension long
  obtain ⟨blocks, terminal, inventory, tree, repaired, leaves, readers, empty, noEmpty, good, bad⟩ :=
    source.section15CombinedCell_exists_repaired_native_counts wf allC full noTwo noEmpty
      orientation profile notPrimitive d epsilon support contained ordered trace shapes
  have enough := many.trans good
  have badOne : section15QualifiedNativeBadCount inventory = 1 := bad.trans one
  have excluded := source.section15GrowthOriginalExtraction_noExceptional
    wf allC full noTwo plan growth w active
  have classification := repaired.native_classification shapes excluded inventory terminal
    (readers.trans leaves) empty
  refine ⟨inventory, tree, readers, noEmpty, classification, enough, badOne, ?_⟩
  rw [badOne, Nat.cast_one, mul_one]
  have enoughReal : (section15FinalD d : ℝ) ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by exact_mod_cast enough
  exact (section15Final_growth d dimension).trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left enoughReal (by positivity [initialLinkUpsilon_pos d])) _)

end
end Boltzmann.Molecule.MoleculeData
