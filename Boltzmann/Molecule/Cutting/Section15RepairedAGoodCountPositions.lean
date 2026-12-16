module

public import Boltzmann.Molecule.Cutting.Section15RepairedATrace

/-!
# Literal block boundaries in the constructed A-repair trace

Source: Proposition 15.1's repair bookkeeping. Every original record has
one nonempty actual output block. Its first leaf is located at the sum
of the lengths of the preceding blocks. These offsets strictly increase,
even when different output occurrences have equal molecule data/readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- At the original record index, the actual block uses exactly the
flattened previous blocks as its earlier-reader prefix. -/
theorem Section15RepairedABlocks.at_index {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks}
    (trace : M.Section15RepairedABlocks d epsilon support prior records blocks)
    (i : Fin records.length) :
    let block := blocks.get ⟨i.val, by simpa only [trace.length] using i.isLt⟩
    block ≠ [] ∧
      (M.PieceIsThirtyThreeA (records.get i).1 (records.get i).2 →
        M.Section15ARepairBlockGood d epsilon support
          (prior ++ (blocks.take i.val).flatten) block) := by
  induction trace with
  | nil => exact Fin.elim0 i
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro nonempty good
    · simpa only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
        List.take_succ_cons, List.flatten_cons, List.append_assoc] using ih j

/-- Nonempty actual blocks give strictly increasing first-leaf offsets. -/
theorem Section15RepairedABlocks.offset_lt {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks}
    (trace : M.Section15RepairedABlocks d epsilon support prior records blocks)
    {i j : ℕ} (less : i < j) (bound : j < records.length) :
    (blocks.take i).flatten.length < (blocks.take j).flatten.length := by
  induction trace generalizing i j with
  | nil => simp at bound
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have positive : 0 < block.length := List.length_pos_iff.mpr nonempty
        simp only [List.take_zero, List.flatten_nil, List.length_nil,
          List.take_succ_cons, List.flatten_cons, List.length_append]
        omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have next := ih (i := i) (j := j) (by omega) (by simpa using bound)
        simpa only [List.take_succ_cons, List.flatten_cons, List.length_append,
          Nat.add_lt_add_iff_left] using next

theorem Section15RepairedABlocks.offset_injective {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks}
    (trace : M.Section15RepairedABlocks d epsilon support prior records blocks) :
    Function.Injective (fun i : Fin records.length => (blocks.take i.val).flatten.length) := by
  apply StrictMono.injective
  intro i j less
  exact trace.offset_lt less j.isLt

end
end Boltzmann.Molecule.RawIncidence
