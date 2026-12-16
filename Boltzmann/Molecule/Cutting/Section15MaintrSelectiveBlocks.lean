module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountCore
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes

/-!
# Chronological certificates for selective MAINTR core blocks

Source: Lemma 12.6 and Proposition 15.10(2). Each literal original core
action emits a nonempty block. A counted pair/greedy action has a real
same-reader good witness within its block, and all thirty-three outputs
are good. The earlier list includes the exact preceding repaired blocks
and the part of the current block before the witness. The construction
of this certificate from real cuts is separate; this definition alone
does not assume or establish a paper-level gain or cutting algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

inductive Section15MaintrSelectiveBlocks (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    List (ToyCutReadOutput M d) → List (Finset M.Atom × ToyMainAction M) →
      List (List (ToyCutReadOutput M d)) → Prop
  | nil (prior) : Section15MaintrSelectiveBlocks M d epsilon support prior [] []
  | cons {prior steps blocks S op block}
      (nonempty : block ≠ []) (bounded : block.length ≤ 2)
      (shapes : ∀ output ∈ block,
        output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ)
      (pairs : ∀ output ∈ block,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)
      (witness : op.isPairOrGreedy = true → ∃ before output after,
        block = before ++ output :: after ∧
        M.Section15SelectiveRawGood d epsilon support (prior ++ before) output)
      (tail : Section15MaintrSelectiveBlocks M d epsilon support (prior ++ block) steps blocks) :
      Section15MaintrSelectiveBlocks M d epsilon support prior ((S, op) :: steps) (block :: blocks)

theorem Section15MaintrSelectiveBlocks.length {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior steps blocks}
    (trace : M.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks) :
    blocks.length = steps.length := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- The candidate at each original action is located in its exact block
and sees the actual chronological prefix, including any inner free leaf. -/
theorem Section15MaintrSelectiveBlocks.at_index {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior steps blocks}
    (trace : M.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks)
    (i : Fin steps.length) (counted : (steps.get i).2.isPairOrGreedy = true) :
    let block := blocks.get ⟨i.val, by simpa only [trace.length] using i.isLt⟩
    ∃ j : Fin block.length,
      M.Section15SelectiveRawGood d epsilon support
        (prior ++ (blocks.take i.val).flatten ++ block.take j.val) (block.get j) := by
  induction trace with
  | nil => exact Fin.elim0 i
  | @cons prior steps blocks S op block nonempty bounded shapes pairs witness tail ih =>
    refine Fin.cases ?_ (fun k => ?_) i counted
    · intro headCounted
      have candidate := section15SelectiveRawGood_block_position (witness headCounted)
      simpa using candidate
    · intro tailCounted
      simpa only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
        List.take_succ_cons, List.flatten_cons, List.append_assoc] using ih k tailCounted

theorem Section15MaintrSelectiveBlocks.shapes {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior steps blocks}
    (trace : M.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks) :
    ∀ output ∈ blocks.flatten,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  induction trace with
  | nil => simp
  | cons nonempty bounded shapes pairs witness tail ih =>
    intro output member
    exact (List.mem_append.mp member).elim (shapes output) (ih output)

theorem Section15MaintrSelectiveBlocks.pairs_good {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior steps blocks}
    (trace : M.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks) :
    ∀ output ∈ blocks.flatten,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ := by
  induction trace with
  | nil => simp
  | cons nonempty bounded shapes pairs witness tail ih =>
    intro output member
    exact (List.mem_append.mp member).elim (pairs output) (ih output)

theorem Section15MaintrSelectiveBlocks.output_length {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior steps blocks}
    (trace : M.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks) :
    steps.length ≤ blocks.flatten.length ∧ blocks.flatten.length ≤ 2 * steps.length := by
  induction trace with
  | nil => simp
  | cons nonempty bounded shapes pairs witness tail ih =>
    have positive := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

end
end Boltzmann.Molecule.RawIncidence
