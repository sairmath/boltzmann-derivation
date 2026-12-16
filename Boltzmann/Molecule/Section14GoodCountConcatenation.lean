module

public import Boltzmann.Molecule.Section14GoodCountRestriction

/-!
# Original good counts add across the chronological cluster blocks

A free-reference witness in an earlier component of its own block is
still earlier after previous blocks are prepended. Thus concatenation
preserves both blocks' counted good positions, with their literal order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem good_prepend {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (prior earlier : M.CutMolecule) (X : M.CutComponent) (good : ctx.IsGood earlier X) :
    ctx.IsGood (prior ++ earlier) X := by
  have keep {n : M.Atom} {p : M.Port}
      (old : GoodnessContext.EarlierLivePort earlier n p) :
      GoodnessContext.EarlierLivePort (prior ++ earlier) n p := by
    obtain ⟨Y, member, atom, owner, live⟩ := old
    exact ⟨Y, List.mem_append_right _ member, atom, owner, live⟩
  rcases good with three | pairA | pairB | pair44 | four
  · left
    obtain ⟨shape, n, atoms, e, fixed, owner, witness⟩ := three
    refine ⟨shape, n, atoms, e, fixed, owner, ?_⟩
    rcases witness with ⟨n', e', earlier, close⟩ | ends
    · exact Or.inl ⟨n', e', keep earlier, close⟩
    · exact Or.inr ends
  · exact Or.inr (Or.inl pairA)
  · exact Or.inr (Or.inr (Or.inl pairB))
  · exact Or.inr (Or.inr (Or.inr (Or.inl pair44)))
  · right; right; right; right
    obtain ⟨shape, n, atoms, witness⟩ := four
    refine ⟨shape, n, atoms, ?_⟩
    rcases witness with ⟨n', e', earlier, close⟩ | ends
    · exact Or.inl ⟨n', e', keep earlier, close⟩
    · exact Or.inr ends

/-- Good positions of both actual chronological blocks survive their
concatenation, including references to earlier components within a block. -/
theorem section14_goodCount_append {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (first second : M.CutMolecule) :
    ctx.goodCount first + ctx.goodCount second ≤ ctx.goodCount (first ++ second) := by
  unfold GoodnessContext.goodCount
  simp only [← List.countP_eq_length_filter, List.length_append, List.range_add,
    List.countP_append, List.countP_map]
  apply Nat.add_le_add
  · apply List.countP_mono_left
    intro i member good
    have bound : i < first.length := List.mem_range.mp member
    simp only [decide_eq_true_eq] at good ⊢
    obtain ⟨X, position, counted⟩ := good
    refine ⟨X, ?_, ?_⟩
    · rwa [List.getElem?_append_left bound]
    · rwa [List.take_append_of_le_length (Nat.le_of_lt bound)]
  · apply List.countP_mono_left
    intro i _ good
    simp only [Function.comp_apply, decide_eq_true_eq] at good ⊢
    obtain ⟨X, position, counted⟩ := good
    refine ⟨X, ?_, ?_⟩
    · rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [List.take_length_add_append]
      exact good_prepend ctx first (second.take i) X counted

/-- Summing the original block counts gives a lower bound for the one
literal final component list used by the whole operation sequence. -/
theorem section14_goodCount_flatten {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (blocks : List M.CutMolecule) :
    (blocks.map ctx.goodCount).sum ≤ ctx.goodCount blocks.flatten := by
  induction blocks with
  | nil => simp [GoodnessContext.goodCount]
  | cons first rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons]
      exact (Nat.add_le_add_left ih _).trans (section14_goodCount_append ctx first rest.flatten)

end
end Boltzmann.Molecule.RawIncidence
