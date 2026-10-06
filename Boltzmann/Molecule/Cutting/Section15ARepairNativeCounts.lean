module

public import Boltzmann.Molecule.Cutting.Section15ARepairNativeClassification
public import Boltzmann.Molecule.Cutting.Section15NativeCounts

/-!
# Position-preserving native count contribution of an actual A-repair block

Source: Definition 9.4 and Proposition 15.1. The first repaired output is
counted at its literal position AFTER its actual prior list. Repeated
molecule data or equal readers at different cuts do not identify counted
components. This is a local insertion theorem into a type-qualified actual
inventory; it neither rearranges leaves nor resets previous witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

theorem Section15ARepairNativeClassified.first_good {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior outputs : List (Section15NativeOutput source d)}
    (classified : Section15ARepairNativeClassified epsilon support prior outputs) :
    ∃ first tail, outputs = first :: tail ∧ tail.length ≤ 1 ∧
      Section15NativeOutput.Good epsilon support prior first := by
  rcases classified.1 with ⟨first, equal, good⟩ | ⟨first, second, equal, good, _⟩
  · exact ⟨first, [], equal, by simp, good⟩
  · exact ⟨first, [second], equal, by simp, good⟩

/-- An actual Good after an arbitrary exact prefix supplies a counted
native component at that exact prefix length. The component coordinate
is a real component of the same output, not a chosen same-data leaf. -/
theorem section15QualifiedNativeGoodEntry_of_prefix {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (inventory : Section15QualifiedNativeInventory source d)
    (prior : List (Section15NativeOutput source d))
    (first : Section15NativeOutput source d) (later : List (Section15NativeOutput source d))
    (sequence : inventory.outputs = prior ++ first :: later)
    (good : Section15NativeOutput.Good epsilon support prior first) :
    ∃ entry : {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
        (inventory.outputs.get entry.1)}, entry.val.1.val = prior.length := by
  let i : Fin inventory.outputs.length := ⟨prior.length, by simp [sequence]⟩
  have atIndex : inventory.outputs.get i = first := by
    simp [i, sequence, List.get_eq_getElem]
  have beforeIndex : inventory.outputs.take i.val = prior := by
    simp [i, sequence]
  have goodAt : Section15NativeOutput.Good epsilon support
      (inventory.outputs.take i.val) (inventory.outputs.get i) := by
    rw [atIndex, beforeIndex]
    exact good
  have positive : 0 < Nat.card (inventory.outputs.get i).1.1.incidence.MoleculeComponent := by
    rw [goodAt.1.2.2.2]
    decide
  obtain ⟨component⟩ := (Nat.card_pos_iff.mp positive).1
  exact ⟨⟨⟨i, component⟩, goodAt⟩, rfl⟩

/-- Inserting this exact block into a qualified actual leaf list retains
the first Good at the original block boundary. This boundary can be used
to inject many disjoint blocks into distinct native-component positions. -/
theorem Section15ARepairNativeClassified.counted_first {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior outputs : List (Section15NativeOutput source d)}
    (classified : Section15ARepairNativeClassified epsilon support prior outputs)
    (inventory : Section15QualifiedNativeInventory source d)
    (later : List (Section15NativeOutput source d))
    (sequence : inventory.outputs = prior ++ outputs ++ later) :
    ∃ entry : {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
        (inventory.outputs.get entry.1)}, entry.val.1.val = prior.length := by
  obtain ⟨first, tail, equal, _, good⟩ := classified.first_good
  apply section15QualifiedNativeGoodEntry_of_prefix inventory prior first (tail ++ later) _ good
  simpa only [equal, List.append_assoc, List.cons_append] using sequence

/-- Local positivity with the actual prior prefix, not a standalone count
of the block with its time witnesses erased. Other outputs in the complete
inventory are not asserted good or non-Bad by this local theorem. -/
theorem Section15ARepairNativeClassified.good_count_pos {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior outputs : List (Section15NativeOutput source d)}
    (classified : Section15ARepairNativeClassified epsilon support prior outputs)
    (inventory : Section15QualifiedNativeInventory source d)
    (later : List (Section15NativeOutput source d))
    (sequence : inventory.outputs = prior ++ outputs ++ later) :
    1 ≤ section15QualifiedNativeGoodCount epsilon support inventory := by
  obtain ⟨entry, _⟩ := classified.counted_first inventory later sequence
  exact section15QualifiedNativeGoodCount_pos inventory entry.val.1 entry.property

end
end Boltzmann.Molecule
