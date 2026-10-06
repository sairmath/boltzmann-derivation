module

public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBBasic
public import Boltzmann.Molecule.Cutting.Section15CombinedLongGrowthGain

/-!
# Section 15 DOWN exports: the long-growth branch has no `{33B}` leaf

Locked arXiv:2408.07818v3: Proposition 15.1 case (1) (printed p. 186) and
Lemma 12.6, as in the original module.

`section15CombinedCell_long_growth_native_gain` builds its native cut tree
from the repaired blocks of the original growth records followed by one
terminal leaf without molecule components
(`section15CombinedCell_exists_repaired_native_counts`). The original
records have no `{33B}` and no `{44}` entry
(`section15GrowthOriginalExtraction_noExceptional`), and the repair keeps
this on every block leaf (`Section15RepairedABlocks.no_exceptional`).

* `section15CombinedCell_long_growth_native_gain_noB`: the same binders, the
  same proof and the same conclusion, plus the last conjunct
  `∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ
  Finset.univ` on the same tree; the terminal leaf is not `{33B}` by
  `section15ExportNoB_of_isEmpty`.

Nonclaims: the `{33B}` separation, the other Section 15 branches and their
dispatch are not treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **Twin of `section15CombinedCell_long_growth_native_gain` with no `{33B}`
leaf**: the same binders and conclusion, and no leaf of the same native cut
tree is a `{33B}` molecule. -/
theorem section15CombinedCell_long_growth_native_gain_noB (source : MoleculeData)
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
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  have noEmpty := source.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native n
  obtain ⟨m, active, plan, trace, shapes, _, many, one⟩ :=
    source.section15GrowthOriginalExtraction_exists_long wf allC full noTwo growth w chain d dimension long
  obtain ⟨blocks, terminal, inventory, tree, repaired, leaves, readers, empty, outputsNoEmpty,
      good, bad⟩ :=
    source.section15CombinedCell_exists_repaired_native_counts wf allC full noTwo noEmpty
      orientation profile notPrimitive d epsilon support contained ordered trace shapes
  have enough := many.trans good
  have badOne : section15QualifiedNativeBadCount inventory = 1 := bad.trans one
  have excluded := source.section15GrowthOriginalExtraction_noExceptional
    wf allC full noTwo plan growth w active
  have classification := repaired.native_classification shapes excluded inventory terminal
    (readers.trans leaves) empty
  have noB : ∀ leaf ∈ tree.leaves,
      ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
    intro leaf member
    rw [leaves] at member
    rcases List.mem_append.mp member with block | final
    · exact (repaired.no_exceptional excluded leaf block).1
    · rw [List.mem_singleton.mp final]
      exact section15ExportNoB_of_isEmpty empty
  refine ⟨inventory, tree, readers, outputsNoEmpty, classification, enough, badOne, ?_, noB⟩
  rw [badOne, Nat.cast_one, mul_one]
  have enoughReal : (section15FinalD d : ℝ) ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by exact_mod_cast enough
  exact (section15Final_growth d dimension).trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left enoughReal (by positivity [initialLinkUpsilon_pos d])) _)

end
end Boltzmann.Molecule.MoleculeData
