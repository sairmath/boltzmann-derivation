module

public import Boltzmann.Molecule.Cutting.Section15RepairedANativeInventory
public import Boltzmann.Molecule.Cutting.Section15RepairedAGoodCount

/-!
# Actual native counts after repairing every original A-record

Source: Proposition 15.1 and Lemma 12.6. The original record trace is
replayed by genuine cuts, with its outer fixed remainder retained at
every recursive step. Distinct original A-record positions contribute
distinct actual native Good components of that SAME inventory; its
independent Bad count is exactly the original Four-record multiplicity.
The algorithm supplying the original trace is a separate construction.
This theorem does not assert classification of all elementary leaves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_exists_repaired_native_counts (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (noEmpty : source.incidence.emptyEndEdges = ∅)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {records : List (Finset source.incidence.Atom × Finset source.incidence.Atom)}
    (trace : source.incidence.Section15OptionOneOriginalTrace Finset.univ records ∅)
    (shapes : ∀ entry ∈ records, source.incidence.PieceIsElementary entry.1 entry.2) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (terminal : ToyCutReadOutput source.incidence d)
      (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15RepairedABlocks d epsilon support [] records blocks ∧
      tree.leaves = blocks.flatten ++ [terminal] ∧
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      IsEmpty terminal.1.incidence.MoleculeComponent ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      (records.filter fun entry => decide
        (source.incidence.PieceIsThirtyThreeA entry.1 entry.2)).length ≤
        section15QualifiedNativeGoodCount epsilon support inventory ∧
      section15QualifiedNativeBadCount inventory =
        (records.filter fun entry => decide (source.incidence.PieceIsFour entry.1 entry.2)).length := by
  obtain ⟨blocks, terminal, inventory, tree, repaired, leaves, readers, empty, noEmpty, bad⟩ :=
    source.section15CombinedCell_exists_repaired_native_inventory wf allC full noTwo noEmpty
      orientation profile notPrimitive d epsilon support contained ordered trace shapes
  refine ⟨blocks, terminal, inventory, tree, repaired, leaves, readers, empty, noEmpty, ?_, bad⟩
  exact repaired.native_good_count_lower inventory [terminal]
    (by simpa only [List.nil_append] using readers.trans leaves)

end
end Boltzmann.Molecule.MoleculeData
