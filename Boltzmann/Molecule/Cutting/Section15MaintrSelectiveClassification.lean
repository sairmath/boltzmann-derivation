module

public import Boltzmann.Molecule.Cutting.Section15NativeCounts
public import Boltzmann.Molecule.Cutting.Section15ARepairNativeTree
public import Boltzmann.Molecule.Cutting.Section15RepairedANativeInventory

/-!
# Classify an actual selectively repaired native tree

Source: Definition 9.4, Remark 9.5 and Proposition 15.10(2). Elementary
leaves with no forty-four are classified using their real B-goodness;
A-shaped leaves may remain Normal. Four remains independently Bad even
when it is also Good. Actual tree invariants derive native qualification,
and retained component-empty leaves create no fictitious positions.
This is a compositional tree interface; source clients must construct
the tree and prove its leaf shapes and actual same-reader B-goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

theorem Section15NativeOutput.selective_classification {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (prior : List (Section15NativeOutput source d)) (output : Section15NativeOutput source d)
    (native : Section15NativeCComponent output.1.1)
    (elementary : output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ)
    (noFortyFour : ¬ output.1.1.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (goodB : output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
      output.1.1.incidence.ToyGoodThirtyThree output.1.1.layers d epsilon
        (output.1.2 '' support) Finset.univ Finset.univ) :
    output.Good epsilon support prior ∨ output.Normal epsilon support prior ∨ output.Bad := by
  by_cases four : output.1.1.incidence.PieceIsFour Finset.univ Finset.univ
  · exact Or.inr (Or.inr ⟨native, Or.inl four⟩)
  by_cases bShape : output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ
  · rcases goodB bShape with aGood | bGood
    · exact Or.inl ⟨native, Or.inr (Or.inl aGood)⟩
    · exact Or.inl ⟨native, Or.inr (Or.inr (Or.inl bGood))⟩
  · rcases output.good_or_normal_of_elementary_without_exceptional epsilon support prior native
      elementary four bShape noFortyFour with good | normal
    · exact Or.inl good
    · exact Or.inr (Or.inl normal)

/-- On the actual well-formed no-empty inventory, independent Bad counts
are precisely the raw reader-list Four multiplicity, with no quotienting
of repeated outputs and no discarded component-empty leaf. -/
theorem section15SelectiveNativeBadCount_eq_reader_four {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d)
    (wellFormed : ∀ output ∈ inventory.outputs, output.1.1.WellFormed)
    (noEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) :
    section15QualifiedNativeBadCount inventory =
      RawIncidence.section15RepairedFourCount (inventory.outputs.map Sigma.fst) := by
  rw [section15GrowthNativeBadCount_eq_four inventory noEmpty,
    section15GrowthNativeShapeCount_eq_filter inventory _ ?_]
  · simp only [RawIncidence.section15RepairedFourCount, List.filter_map, List.length_map]
    rfl
  · intro output member four
    rcases inventory.qualified output member with native | empty
    · exact native
    · obtain ⟨atom, _, _⟩ := four
      exact (empty.false (output.1.1.incidence.moleculeComponentOfAtom
        (wellFormed output member).atomsHaveTwoBottomPorts atom)).elim

namespace MoleculeData
open RawIncidence

/-- Derive actual native qualification and full Definition 9.4 partition
from real cut-tree invariants, not a supplied final inventory. -/
theorem section15SelectiveNativeInventory_of_tree (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule)
    (noTwo : source.incidence.NoTwoOvSegments) (noEmpty : source.incidence.emptyEndEdges = ∅)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩)
    (shapes : ∀ leaf ∈ tree.leaves,
      (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        (leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
          leaf.1.incidence.ToyGoodThirtyThree leaf.1.layers d epsilon
            (leaf.2 '' support) Finset.univ Finset.univ)) ∨
      IsEmpty leaf.1.incidence.MoleculeComponent) :
    ∃ inventory : Section15QualifiedNativeInventory source d,
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      ∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1) := by
  have invariant := tree.leaves_invariants wf allC noTwo noEmpty
  let outputs := section15NativeDecorate tree.leaves
    (tree.leaves_origins (Section15NativeReadOrigin.initial source d))
  have forget : outputs.map Sigma.fst = tree.leaves := section15NativeDecorate_forget _ _
  have actual (output : Section15NativeOutput source d) (member : output ∈ outputs) :
      output.1 ∈ tree.leaves := forget ▸ List.mem_map.mpr ⟨output, member, rfl⟩
  have qualified : ∀ output ∈ outputs,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
    intro output member
    have facts := invariant output.1 (actual output member)
    rcases shapes output.1 (actual output member) with shaped | empty
    · exact Or.inl ⟨facts.1, facts.2.1, facts.2.2.1,
        output.1.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2 shaped.1⟩
    · exact Or.inr empty
  let inventory : Section15QualifiedNativeInventory source d := ⟨outputs, qualified⟩
  refine ⟨inventory, forget, fun output member => (invariant output.1 (actual output member)).2.2.2, ?_⟩
  intro entry
  have native := inventory.component_native entry
  have member := actual (inventory.outputs.get entry.1) (List.get_mem _ _)
  rcases shapes _ member with shaped | empty
  · exact Section15NativeOutput.selective_classification epsilon support
      (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) native
      shaped.1 shaped.2.1 shaped.2.2
  · exact (empty.false entry.2).elim

end MoleculeData
end
end Boltzmann.Molecule
