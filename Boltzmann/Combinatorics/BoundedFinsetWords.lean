module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite subsets of bounded cardinality encoded by padded words

A subset of size at most K is enumerated in its first slots and the
remaining slots are None. Its original members are exactly the Some values
of the word, so no subset is collapsed. This gives the uniform bound
(card alphabet + 1)^K, including empty alphabets and K = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

open Classical
noncomputable section

/-- Every finite subset of the finite alphabet with at most K members. -/
abbrev BoundedFinset (α : Type*) (K : ℕ) := {set : Finset α // set.card ≤ K}

private def subsetEnumeration {α : Type*} (set : Finset α) : Fin set.card ≃ set :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe set)).symm

/-- An actual subset enumeration padded only by None after its last member. -/
def boundedFinsetWord {α : Type*} {K : ℕ} (set : BoundedFinset α K) : Fin K → Option α :=
  fun index => if bound : index.1 < set.1.card then
    some ((subsetEnumeration set.1 ⟨index.1, bound⟩).1) else none

/-- Original subset membership is exactly occurrence as a Some word value. -/
theorem mem_boundedFinsetWord_iff {α : Type*} {K : ℕ} (set : BoundedFinset α K) (value : α) :
    value ∈ set.1 ↔ ∃ index, boundedFinsetWord set index = some value := by
  constructor
  · intro member
    let input : set.1 := ⟨value, member⟩
    let position := (subsetEnumeration set.1).symm input
    let index : Fin K := ⟨position.1, position.2.trans_le set.2⟩
    refine ⟨index, ?_⟩
    rw [boundedFinsetWord, dif_pos position.2]
    exact congrArg (fun item : set.1 => some item.1)
      ((subsetEnumeration set.1).apply_symm_apply input)
  · rintro ⟨index, occurrence⟩
    unfold boundedFinsetWord at occurrence
    split_ifs at occurrence with bound
    · have same := Option.some.inj occurrence
      rw [← same]
      exact (subsetEnumeration set.1 ⟨index.1, bound⟩).2

/-- Equal padded words imply equality of the original complete subsets. -/
theorem boundedFinsetWord_injective {α : Type*} {K : ℕ} :
    Function.Injective (boundedFinsetWord (α := α) (K := K)) := by
  intro first second same
  apply Subtype.ext
  apply Finset.ext
  intro value
  rw [mem_boundedFinsetWord_iff, mem_boundedFinsetWord_iff, same]

/-- Count the entire bounded-subset carrier, not a selected enumeration. -/
theorem boundedFinset_card_le (α : Type*) [Fintype α] (K : ℕ) :
    Nat.card (BoundedFinset α K) ≤ (Fintype.card α + 1) ^ K := by
  have bound := Nat.card_le_card_of_injective (boundedFinsetWord (α := α) (K := K))
    boundedFinsetWord_injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using bound

end
end Boltzmann.Combinatorics
