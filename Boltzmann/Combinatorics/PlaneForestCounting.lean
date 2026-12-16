module

public import Boltzmann.Combinatorics.PlaneTreeCounting

/-!
# The existing plane-tree parser also counts ordered forests

Source application: Proposition 7.2, proof part 2. The concatenation of
complete tree codes determines the complete forest, even without supplying
its number of roots. The existing tree parser and base evaluator prove
the fixed-size bounded forest code and count. No new tree-counting kernel
or molecule-enumeration premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.PlaneForest

private theorem code_eq_implies_eq (first second : PlaneForest)
    (same : first.code = second.code) : first = second := by
  cases first with
  | nil =>
    cases second with
    | nil => rfl
    | cons tree rest =>
      cases tree
      simp [PlaneForest.code, PlaneTree.code] at same
  | cons tree rest =>
    cases second with
    | nil =>
      cases tree
      simp [PlaneForest.code, PlaneTree.code] at same
    | cons other tail =>
      obtain ⟨trees, tails⟩ := PlaneTree.code_append_inj tree rest.code other tail.code same
      rw [trees, code_eq_implies_eq rest tail tails]
termination_by first

/-- The existing complete tree parser determines each consecutive tree
and the remaining code, hence the whole ordered forest. -/
theorem code_injective : Function.Injective PlaneForest.code :=
  fun first second same => code_eq_implies_eq first second same

/-- Every ordered forest of the fixed original size and child bound. -/
abbrev BoundedSize (k n : ℕ) :=
  {forest : PlaneForest // forest.numNodes = n ∧ forest.Bounded k}

/-- The existing base evaluator gives a finite code for the complete
bounded forest; empty forests need no separate positive-size premise. -/
def boundedSizeCode (k n : ℕ) (forest : BoundedSize k n) : Fin ((k + 1) ^ n) :=
  ⟨evalBase k forest.1.code, by
    have bound := evalBase_lt k forest.1.code (code_le_of_bounded forest.1 forest.2.2)
    simpa only [length_code, forest.2.1] using bound⟩

theorem boundedSizeCode_injective (k n : ℕ) : Function.Injective (boundedSizeCode k n) := by
  intro first second same
  apply Subtype.ext
  apply code_injective
  apply evalBase_inj k n first.1.code second.1.code
  · exact first.1.length_code.trans first.2.1
  · exact second.1.length_code.trans second.2.1
  · exact code_le_of_bounded first.1 first.2.2
  · exact code_le_of_bounded second.1 second.2.2
  · exact congrArg Fin.val same

/-- The complete fixed-size bounded forest carrier has exponential size. -/
theorem boundedSize_card_le_pow (k n : ℕ) :
    Nat.card (BoundedSize k n) ≤ (k + 1) ^ n := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective (boundedSizeCode k n) (boundedSizeCode_injective k n)

end Boltzmann.Combinatorics.PlaneForest
