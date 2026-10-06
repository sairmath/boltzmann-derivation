module

public import Boltzmann.HardSphere.BFKCollisionBlocks

/-!
# Finite-alphabet closure of the BFK collision induction

This module supplies the purely combinatorial induction after the geometric
complete-pair estimate has been proved. Its input is a hereditary class of
finite collision words and a uniform bound on the actual fixed-size block
pairs constructed in `BFKCollisionBlocks`. It derives a length bound from the
number of labels occurring in the word.

The recurrence retains both the incomplete-block `+ 1` and the final short
suffix. In particular its empty-alphabet value is zero while its one-label
value is positive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- Explicit finite-alphabet recurrence, with the exact fixed-block offsets
from the complete-pair length bound. -/
def bfkCollisionRecurrence (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (2 * T + 2) * (bfkCollisionRecurrence T k + 1)

/-- The empty alphabet permits no collisions. -/
@[simp] theorem bfkCollisionRecurrence_zero (T : ℕ) :
    bfkCollisionRecurrence T 0 = 0 := rfl

/-- The nonzero successor recurrence required by the BFK induction. -/
@[simp] theorem bfkCollisionRecurrence_succ (T k : ℕ) :
    bfkCollisionRecurrence T (k + 1) =
      (2 * T + 2) * (bfkCollisionRecurrence T k + 1) := rfl

/-- Adding an allowed obstacle strictly increases this uniform bound. -/
theorem bfkCollisionRecurrence_strictMono (T : ℕ) : StrictMono (bfkCollisionRecurrence T) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [bfkCollisionRecurrence_succ]
  nlinarith

/-- A simple closed exponential bound on the recurrence. -/
theorem bfkCollisionRecurrence_lt_pow (T k : ℕ) :
    bfkCollisionRecurrence T k < (2 * T + 3) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hle : bfkCollisionRecurrence T k + 1 ≤ (2 * T + 3) ^ k := by omega
      have hm := Nat.mul_le_mul_left (2 * T + 2) hle
      have hp : 0 < (2 * T + 3) ^ k := pow_pos (by omega) _
      rw [bfkCollisionRecurrence_succ, pow_succ]
      nlinarith

variable {α : Type*} [DecidableEq α]

/-- A contiguous subword omitting an occurring label has strictly fewer
actual labels. This is the precise induction decrease. -/
theorem infix_alphabet_card_lt_of_not_covers (word subword : List α)
    (isInfix : subword <:+: word)
    (omits : ¬word.toFinset ⊆ subword.toFinset) :
    subword.toFinset.card < word.toFinset.card := by
  apply Finset.card_lt_card
  apply lt_of_le_not_ge
  · intro a ha
    exact List.mem_toFinset.mpr (isInfix.subset (List.mem_toFinset.mp ha))
  · exact omits

/-- Finite-alphabet induction for a hereditary class of collision words.
`pairBound` is the geometric input: after all proper-alphabet subpaths have
the inductive bound `B`, the explicitly constructed complete-pair count is at
most `T`. The conclusion, the word-length bound, is derived here. -/
theorem collisionWord_length_le_recurrence_of_card_le
    (Valid : List α → Prop) (T : ℕ)
    (hereditary : ∀ word subword : List α,
      Valid word → subword <:+: word → Valid subword)
    (pairBound : ∀ (word : List α) (B : ℕ), Valid word →
      (∀ subword : List α, subword <:+: word →
        ¬word.toFinset ⊆ subword.toFinset → subword.length ≤ B) →
      collisionWordPairCount word B ≤ T)
    (k : ℕ) (word : List α) (valid : Valid word) (cardBound : word.toFinset.card ≤ k) :
    word.length ≤ bfkCollisionRecurrence T k := by
  induction k generalizing word with
  | zero =>
      cases word with
      | nil => simp
      | cons a tail =>
          have hp : 0 < (a :: tail).toFinset.card :=
            Finset.card_pos.mpr ⟨a, by simp⟩
          omega
  | succ k ih =>
      have hproper : ∀ subword : List α, subword <:+: word →
          ¬word.toFinset ⊆ subword.toFinset →
            subword.length ≤ bfkCollisionRecurrence T k := by
        intro subword hinfix homits
        have hcard := infix_alphabet_card_lt_of_not_covers word subword hinfix homits
        exact ih subword (hereditary word subword valid hinfix) (by omega)
      have hp := pairBound word (bfkCollisionRecurrence T k) valid hproper
      exact collisionWord_length_le_of_pairCount_le word (bfkCollisionRecurrence T k) T hp

/-- Uniform length bound indexed by exactly the labels occurring in the
actual finite collision word. -/
theorem collisionWord_length_le_recurrence
    (Valid : List α → Prop) (T : ℕ)
    (hereditary : ∀ word subword : List α,
      Valid word → subword <:+: word → Valid subword)
    (pairBound : ∀ (word : List α) (B : ℕ), Valid word →
      (∀ subword : List α, subword <:+: word →
        ¬word.toFinset ⊆ subword.toFinset → subword.length ≤ B) →
      collisionWordPairCount word B ≤ T)
    (word : List α) (valid : Valid word) :
    word.length ≤ bfkCollisionRecurrence T word.toFinset.card :=
  collisionWord_length_le_recurrence_of_card_le Valid T hereditary pairBound
    word.toFinset.card word valid le_rfl

/-- A fixed finite ambient obstacle family gives a bound independent of
the trajectory and of which obstacles that trajectory visits. -/
theorem collisionWord_length_le_recurrence_of_alphabet
    (Valid : List α → Prop) (T : ℕ)
    (hereditary : ∀ word subword : List α,
      Valid word → subword <:+: word → Valid subword)
    (pairBound : ∀ (word : List α) (B : ℕ), Valid word →
      (∀ subword : List α, subword <:+: word →
        ¬word.toFinset ⊆ subword.toFinset → subword.length ≤ B) →
      collisionWordPairCount word B ≤ T)
    (alphabet : Finset α) (word : List α) (valid : Valid word)
    (labels : word.toFinset ⊆ alphabet) :
    word.length ≤ bfkCollisionRecurrence T alphabet.card :=
  collisionWord_length_le_recurrence_of_card_le Valid T hereditary pairBound
    alphabet.card word valid (Finset.card_le_card labels)

end Boltzmann.HardSphere
