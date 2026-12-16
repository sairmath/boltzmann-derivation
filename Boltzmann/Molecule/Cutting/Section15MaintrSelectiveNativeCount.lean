module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountEntry
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountPositions

/-!
# Selected local block candidates inject into actual native Good positions

Source: Definition 9.4 and the multiplicity bookkeeping for Proposition
15.10. The domain is a finite set of distinct BLOCK OCCURRENCE indices.
Each selected block supplies a candidate at its own actual local index,
on exactly the earlier flattened reader prefix. Actual nested positions
are proved injective; equal molecule data/readers never merge positions.

The complete qualified inventory and its exact raw reader decomposition
are explicit structural inputs. The concrete MAINTR repair must construct
these and its local candidate proofs elsewhere. No global gain, candidate
injection, or original proposition closure is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Each selected block contributes one distinct actual native Good.
Unselected blocks may be empty; selected blocks have their proved local
candidate index. The arbitrary initial and terminal lists remain intact. -/
theorem section15SelectiveRawGood_native_count {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (blocks : List (List (ToyCutReadOutput source.incidence d)))
    (selected : Finset (Fin blocks.length))
    (inventory : Section15QualifiedNativeInventory source d)
    (prior later : List (ToyCutReadOutput source.incidence d))
    (sequence : inventory.outputs.map Sigma.fst = prior ++ blocks.flatten ++ later)
    (witnesses : ∀ i ∈ selected, ∃ j : Fin (blocks.get i).length,
      source.incidence.Section15SelectiveRawGood d epsilon support
        (prior ++ (blocks.take i.val).flatten ++ (blocks.get i).take j.val)
        ((blocks.get i).get j)) :
    selected.card ≤ section15QualifiedNativeGoodCount epsilon support inventory := by
  let Selected := {i : Fin blocks.length // i ∈ selected}
  let GoodEntry := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}
  let localIndex (i : Selected) : Fin (blocks.get i.val).length :=
    Classical.choose (witnesses i.val i.property)
  have target (i : Selected) : ∃ entry : GoodEntry,
      entry.val.1.val = prior.length + (blocks.take i.val.val).flatten.length + (localIndex i).val := by
    let block := blocks.get i.val
    let j := localIndex i
    have candidate := Classical.choose_spec (witnesses i.val i.property)
    have complete : inventory.outputs.map Sigma.fst =
        (prior ++ (blocks.take i.val.val).flatten ++ block.take j.val) ++ [block.get j] ++
          (block.drop (j.val + 1) ++ (blocks.drop (i.val.val + 1)).flatten ++ later) := by
      rw [sequence, section15SelectiveBlock_position_decomposition blocks i.val j]
      simp only [block, List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨entry, boundary⟩ := section15SelectiveRawGood_native_entry inventory
      (prior ++ (blocks.take i.val.val).flatten ++ block.take j.val) (block.get j)
      (block.drop (j.val + 1) ++ (blocks.drop (i.val.val + 1)).flatten ++ later) complete candidate
    refine ⟨entry, ?_⟩
    have taken : (block.take j.val).length = j.val := by
      rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt j.isLt)
    simpa only [List.length_append, taken, Nat.add_assoc] using boundary
  let assign (i : Selected) : GoodEntry := Classical.choose (target i)
  have injective : Function.Injective assign := by
    intro i k equal
    have boundaryEq := (Classical.choose_spec (target i)).symm.trans
      ((congrArg (fun entry : GoodEntry => entry.val.1.val) equal).trans
        (Classical.choose_spec (target k)))
    have offsets : (blocks.take i.val.val).flatten.length + (localIndex i).val =
        (blocks.take k.val.val).flatten.length + (localIndex k).val := by
      omega
    have samePositions :
        (⟨i.val, localIndex i⟩ : (index : Fin blocks.length) × Fin (blocks.get index).length) =
          ⟨k.val, localIndex k⟩ := section15SelectiveBlock_position_injective blocks offsets
    exact Subtype.ext (congrArg Sigma.fst samePositions)
  calc
    selected.card = Nat.card Selected := by
      simp only [Selected, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card GoodEntry := Nat.card_le_card_of_injective assign injective
    _ = _ := rfl

end
end Boltzmann.Molecule
