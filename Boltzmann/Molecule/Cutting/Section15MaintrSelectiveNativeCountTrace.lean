module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveBlocks
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCount

/-!
# Original pair/greedy occurrence count in a selective native inventory

Source: Proposition 15.10's chronological pair/greedy bookkeeping.
The established per-action selective-block certificate supplies each
candidate on its exact earlier reader prefix. The block/step length
identity reindexes literal occurrences, and the native counting theorem
proves their distinct actual Good contributions. Repeated source actions
or equal output values are still counted at distinct positions.

The concrete algorithm must construct this trace and its qualified
inventory elsewhere. This bridge assumes neither a final gain nor an
injection and does not by itself close an original paper proposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Filtering a list by a Boolean flag counts the matching literal
position indices, not a set of distinct entry values. -/
theorem section15Selective_flag_count_eq_card {α : Type*}
    (entries : List α) (flag : α → Bool) :
    (entries.filter flag).length =
      (Finset.univ.filter fun i : Fin entries.length => flag (entries.get i) = true).card := by
  have sumEq := Finset.sum_boole (R := ℕ)
    (fun i : Fin entries.length => flag (entries.get i) = true) Finset.univ
  simp only [Nat.cast_id] at sumEq
  rw [← sumEq]
  clear sumEq
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    by_cases hit : flag entry = true
    · simp only [List.filter_cons, hit, ite_true, List.length_cons]
      rw [ih, Nat.add_comm]
      congr 1
    · have miss : flag entry = false := Bool.eq_false_iff.mpr hit
      simp only [List.filter_cons, miss, Bool.false_eq_true, ite_false]
      rw [ih, Nat.zero_add]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl

namespace RawIncidence

/-- Every original counted pair/greedy action contributes a different
actual native Good in this same complete chronological reader inventory. -/
theorem Section15MaintrSelectiveBlocks.native_good_count_lower
    {source : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    {prior steps blocks}
    (trace : source.incidence.Section15MaintrSelectiveBlocks d epsilon support prior steps blocks)
    (inventory : Section15QualifiedNativeInventory source d)
    (later : List (ToyCutReadOutput source.incidence d))
    (sequence : inventory.outputs.map Sigma.fst = prior ++ blocks.flatten ++ later) :
    (steps.filter fun entry => entry.2.isPairOrGreedy).length ≤
      section15QualifiedNativeGoodCount epsilon support inventory := by
  let counted := Finset.univ.filter fun i : Fin steps.length => (steps.get i).2.isPairOrGreedy = true
  let reindex : Fin steps.length ↪ Fin blocks.length :=
    ⟨fun i => ⟨i.val, by simpa only [trace.length] using i.isLt⟩,
      fun _ _ equal => Fin.ext (congrArg (fun index : Fin blocks.length => index.val) equal)⟩
  let selected := counted.map reindex
  have candidates : ∀ i ∈ selected, ∃ j : Fin (blocks.get i).length,
      source.incidence.Section15SelectiveRawGood d epsilon support
        (prior ++ (blocks.take i.val).flatten ++ (blocks.get i).take j.val)
        ((blocks.get i).get j) := by
    intro i member
    obtain ⟨original, recorded, rfl⟩ := Finset.mem_map.mp member
    exact trace.at_index original (Finset.mem_filter.mp recorded).2
  calc
    (steps.filter fun entry => entry.2.isPairOrGreedy).length = counted.card :=
      section15Selective_flag_count_eq_card steps (fun entry => entry.2.isPairOrGreedy)
    _ = selected.card := (Finset.card_map reindex).symm
    _ ≤ _ := section15SelectiveRawGood_native_count blocks selected inventory prior later sequence candidates

end RawIncidence
end
end Boltzmann.Molecule
