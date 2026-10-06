module

public import Boltzmann.Molecule.Cutting.Section15RepairedAGoodCountNative

/-!
# Every original A-record contributes a distinct actual native Good

Source: Lemma 12.6 and Proposition 15.1. The domain is the literal original
record position, not the set of distinct selected atom sets. Nonempty
blocks have strictly increasing first-leaf offsets. At that same actual
leaf position the original reader-based good test gives a genuine native
Good component. The complete inventory may include arbitrary initial and
terminal leaves; its exact reader list and type-enforced qualification
are preserved. No final counting inequality is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Record multiplicity agrees with its subtype of literal list indices. -/
theorem section15RepairedA_record_count_eq_card (M : RawIncidence)
    (records : List (Finset M.Atom × Finset M.Atom)) :
    (records.filter fun entry => decide (M.PieceIsThirtyThreeA entry.1 entry.2)).length =
      Nat.card {i : Fin records.length //
        M.PieceIsThirtyThreeA (records.get i).1 (records.get i).2} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sumEq := Finset.sum_boole (R := ℕ)
    (fun i : Fin records.length => M.PieceIsThirtyThreeA (records.get i).1 (records.get i).2)
    Finset.univ
  simp only [Nat.cast_id] at sumEq
  rw [← sumEq]
  clear sumEq
  induction records with
  | nil => simp
  | cons entry records ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    by_cases shape : M.PieceIsThirtyThreeA entry.1 entry.2
    · simp only [List.filter_cons, decide_eq_true shape, ite_true, List.length_cons, ite_eq_left shape]
      rw [ih, Nat.add_comm]
      congr 1
    · simp only [List.filter_cons, decide_eq_false shape, Bool.false_eq_true, ite_false, ite_eq_right shape]
      rw [ih, Nat.zero_add]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl

/-- Original A-record positions inject into native Good components of the
same complete output list. The arbitrary prior list is kept in every
time-dependent good test; no erased or reordered witnesses are used. -/
theorem Section15RepairedABlocks.native_good_count_lower {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior records blocks}
    (trace : source.incidence.Section15RepairedABlocks d epsilon support prior records blocks)
    (inventory : Section15QualifiedNativeInventory source d)
    (later : List (ToyCutReadOutput source.incidence d))
    (sequence : inventory.outputs.map Sigma.fst = prior ++ blocks.flatten ++ later) :
    (records.filter fun entry => decide
      (source.incidence.PieceIsThirtyThreeA entry.1 entry.2)).length ≤
      section15QualifiedNativeGoodCount epsilon support inventory := by
  let RecordA := {i : Fin records.length //
    source.incidence.PieceIsThirtyThreeA (records.get i).1 (records.get i).2}
  let GoodEntry := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}
  have target (i : RecordA) : ∃ entry : GoodEntry,
      entry.val.1.val = prior.length + (blocks.take i.val.val).flatten.length := by
    let j : Fin blocks.length := ⟨i.val.val, by simpa only [trace.length] using i.val.isLt⟩
    have good := (trace.at_index i.val).2 i.property
    have decomposition : blocks = blocks.take i.val.val ++ blocks.get j :: blocks.drop (i.val.val + 1) := by
      have equal := List.take_append_drop i.val.val blocks
      rw [List.drop_eq_getElem_cons j.isLt] at equal
      exact equal.symm
    have flattened : blocks.flatten = (blocks.take i.val.val).flatten ++ blocks.get j ++
        (blocks.drop (i.val.val + 1)).flatten := by
      conv_lhs => rw [decomposition]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    have complete : inventory.outputs.map Sigma.fst =
        (prior ++ (blocks.take i.val.val).flatten) ++ blocks.get j ++
          ((blocks.drop (i.val.val + 1)).flatten ++ later) := by
      rw [sequence, flattened]
      simp only [List.append_assoc]
    obtain ⟨entry, boundary⟩ := section15QualifiedNativeGoodEntry_of_reader_block inventory
      (prior ++ (blocks.take i.val.val).flatten) (blocks.get j)
      ((blocks.drop (i.val.val + 1)).flatten ++ later) complete good
    exact ⟨entry, by simpa only [List.length_append] using boundary⟩
  let assign (i : RecordA) : GoodEntry := Classical.choose (target i)
  have injective : Function.Injective assign := by
    intro i j equal
    apply Subtype.ext
    apply trace.offset_injective
    have boundaryEq := (Classical.choose_spec (target i)).symm.trans
      ((congrArg (fun entry : GoodEntry => entry.val.1.val) equal).trans
        (Classical.choose_spec (target j)))
    exact Nat.add_left_cancel boundaryEq
  calc
    _ = Nat.card RecordA := source.incidence.section15RepairedA_record_count_eq_card records
    _ ≤ Nat.card GoodEntry := Nat.card_le_card_of_injective assign injective
    _ = _ := rfl

end
end Boltzmann.Molecule.RawIncidence
