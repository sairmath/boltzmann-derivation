module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountCore
public import Mathlib.Data.List.Flatten

/-!
# Distinct positions inside literal flattened selective blocks

Source: the list multiplicity bookkeeping used in Proposition 15.10.
This module is purely finite list arithmetic. A chosen position inside
one block precedes every position inside a later block, even if other
blocks are empty and even if the output values/readers repeat. No global
good count or injection is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section

/-- The end of a block is no later than the start of a later block.
No nonemptiness assumption is made for intervening blocks. -/
theorem section15SelectiveBlock_end_le_start {α : Type*} (blocks : List (List α))
    {i k : Fin blocks.length} (less : i < k) :
    (blocks.take i.val).flatten.length + (blocks.get i).length ≤
      (blocks.take k.val).flatten.length := by
  have sub := (List.take_sublist_take_left (l := blocks)
    (show i.val + 1 ≤ k.val by omega)).flatten.length_le
  rw [List.take_succ_eq_append_getElem i.isLt, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at sub
  exact sub

/-- Arbitrary actual positions in different blocks have strictly ordered
flattened positions; equal leaf values do not collapse occurrences. -/
theorem section15SelectiveBlock_position_lt {α : Type*} (blocks : List (List α))
    {i k : Fin blocks.length} (less : i < k)
    (j : Fin (blocks.get i).length) (l : Fin (blocks.get k).length) :
    (blocks.take i.val).flatten.length + j.val <
      (blocks.take k.val).flatten.length + l.val := by
  have endBefore := section15SelectiveBlock_end_le_start blocks less
  have inside := j.isLt
  omega

/-- The two-level occurrence coordinate embeds into the flattened list.
Its domain contains no position for an empty block. -/
theorem section15SelectiveBlock_position_injective {α : Type*} (blocks : List (List α)) :
    Function.Injective (fun position : (i : Fin blocks.length) × Fin (blocks.get i).length =>
      (blocks.take position.1.val).flatten.length + position.2.val) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ same
  have first : i = k := by
    rcases lt_trichotomy i k with less | equal | greater
    · have strict := section15SelectiveBlock_position_lt blocks less j l
      exact False.elim (Nat.ne_of_lt strict same)
    · exact equal
    · have strict := section15SelectiveBlock_position_lt blocks greater l j
      exact False.elim (Nat.ne_of_lt strict same.symm)
  subst k
  have second : j = l := Fin.ext (Nat.add_left_cancel same)
  subst l
  rfl

/-- The exact before/current/after decomposition at a chosen nested
position; this preserves its concrete value and all preceding outputs. -/
theorem section15SelectiveBlock_position_decomposition {α : Type*} (blocks : List (List α))
    (i : Fin blocks.length) (j : Fin (blocks.get i).length) :
    blocks.flatten = ((blocks.take i.val).flatten ++ (blocks.get i).take j.val) ++
      (blocks.get i).get j ::
        ((blocks.get i).drop (j.val + 1) ++ (blocks.drop (i.val + 1)).flatten) := by
  have blocksEq : blocks = blocks.take i.val ++ blocks.get i :: blocks.drop (i.val + 1) := by
    have equal := List.take_append_drop i.val blocks
    rw [List.drop_eq_getElem_cons i.isLt] at equal
    exact equal.symm
  have blockEq : blocks.get i = (blocks.get i).take j.val ++
      (blocks.get i).get j :: (blocks.get i).drop (j.val + 1) := by
    have equal := List.take_append_drop j.val (blocks.get i)
    rw [List.drop_eq_getElem_cons j.isLt] at equal
    exact equal.symm
  calc
    blocks.flatten = (blocks.take i.val).flatten ++ blocks.get i ++
        (blocks.drop (i.val + 1)).flatten := by
      conv_lhs => rw [blocksEq]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    _ = _ := by
      conv_lhs => rw [blockEq]
      simp only [List.append_assoc, List.cons_append]

end
end Boltzmann.Molecule
