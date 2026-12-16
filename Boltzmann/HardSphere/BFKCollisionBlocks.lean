module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Tactic

/-!
# Complete obstacle blocks in a finite collision word

The finite-word part of the BFK induction can use fixed-size blocks. If every
contiguous word omitting an obstacle has at most `B` letters, every full block
of `B + 1` letters meets every obstacle. Consecutive pairs of these blocks
provide the ordered complete-encounter pairs used in the geometric argument.
The `+ 1` also retains the one-collision base case, which would be lost in a
recurrence multiplying the empty-alphabet bound zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

variable {α : Type*}

/-- The `k`th actual contiguous block, with exactly `B + 1` letters whenever
it fits inside the finite collision word. -/
def collisionWordBlock (word : List α) (B k : ℕ) : List α :=
  (word.drop (k * (B + 1))).take (B + 1)

/-- Each block is an infix of the original word; this transports an inductive
proper-obstacle bound without assuming a decomposition certificate. -/
theorem collisionWordBlock_isInfix (word : List α) (B k : ℕ) :
    collisionWordBlock word B k <:+: word := by
  exact ((word.drop (k * (B + 1))).take_prefix (B + 1)).isInfix.trans
    (word.drop_suffix (k * (B + 1))).isInfix

/-- A block fitting in the word has its asserted full size. -/
theorem collisionWordBlock_length (word : List α) (B k : ℕ)
    (fits : (k + 1) * (B + 1) ≤ word.length) :
    (collisionWordBlock word B k).length = B + 1 := by
  simp only [collisionWordBlock, List.length_take, List.length_drop]
  apply Nat.min_eq_left
  rw [Nat.add_mul, Nat.one_mul] at fits
  omega

/-- Membership in a block supplies an actual collision index in the original
word, together with both block-boundary inequalities. -/
theorem collisionWordBlock_member_index (word : List α) (B k : ℕ) (a : α)
    (member : a ∈ collisionWordBlock word B k) :
    ∃ (r : ℕ) (hr : r < word.length), k * (B + 1) ≤ r ∧
      r < (k + 1) * (B + 1) ∧ word[r] = a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp member
  have hi' : i < B + 1 ∧ i < word.length - k * (B + 1) := by
    simpa [collisionWordBlock, List.length_take, List.length_drop] using hi
  have hr : k * (B + 1) + i < word.length := by omega
  refine ⟨k * (B + 1) + i, hr, by omega, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · simpa [collisionWordBlock] using he

/-- Every full block contains all obstacle labels, as a consequence of the
bound for contiguous words omitting a label. -/
theorem collisionWordBlock_complete [DecidableEq α] (word : List α) (alphabet : Finset α)
    (B k : ℕ)
    (properBound : ∀ subword : List α, subword <:+: word →
      ¬alphabet ⊆ subword.toFinset → subword.length ≤ B)
    (fits : (k + 1) * (B + 1) ≤ word.length) :
    alphabet ⊆ (collisionWordBlock word B k).toFinset := by
  by_contra h
  have hb := properBound (collisionWordBlock word B k)
    (collisionWordBlock_isInfix word B k) h
  rw [collisionWordBlock_length word B k fits] at hb
  omega

/-- The exact prefix/block/suffix decomposition, with no omitted or reordered
collision labels. -/
theorem collisionWordBlock_decomposition (word : List α) (B k : ℕ) :
    word = word.take (k * (B + 1)) ++ collisionWordBlock word B k ++
      word.drop ((k + 1) * (B + 1)) := by
  have he : word.drop ((k + 1) * (B + 1)) =
      (word.drop (k * (B + 1))).drop (B + 1) := by
    rw [List.drop_drop]
    congr 1
    ring
  rw [he]
  unfold collisionWordBlock
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- The number of disjoint consecutive complete-block pairs extracted from
the word by the fixed-size construction. -/
def collisionWordPairCount (word : List α) (B : ℕ) : ℕ :=
  word.length / (2 * (B + 1))

/-- Both blocks in every extracted pair fit, and both contain every label.
The exact consecutive offsets are `2*j` and `2*j+1`. -/
theorem collisionWordPair_complete [DecidableEq α] (word : List α) (alphabet : Finset α)
    (B j : ℕ)
    (properBound : ∀ subword : List α, subword <:+: word →
      ¬alphabet ⊆ subword.toFinset → subword.length ≤ B)
    (pair_mem : j < collisionWordPairCount word B) :
    (2 * j + 1) * (B + 1) ≤ word.length ∧
      (2 * j + 2) * (B + 1) ≤ word.length ∧
      alphabet ⊆ (collisionWordBlock word B (2 * j)).toFinset ∧
      alphabet ⊆ (collisionWordBlock word B (2 * j + 1)).toFinset := by
  have hcount : (j + 1) * (2 * (B + 1)) ≤ word.length := by
    apply (Nat.le_div_iff_mul_le (by omega)).mp
    exact pair_mem
  have hfits : (2 * j + 2) * (B + 1) ≤ word.length := by nlinarith
  have hfits' : (2 * j + 1) * (B + 1) ≤ word.length := by nlinarith
  refine ⟨hfits', hfits, ?_, ?_⟩
  · exact collisionWordBlock_complete word alphabet B (2 * j) properBound hfits'
  · exact collisionWordBlock_complete word alphabet B (2 * j + 1) properBound hfits

/-- Blocks belonging to distinct extracted pairs are ordered and disjoint
in the collision-index carrier. -/
theorem collisionWordPair_ranges_ordered (B i j : ℕ) (before : i < j) :
    (2 * i + 2) * (B + 1) ≤ (2 * j) * (B + 1) := by
  apply Nat.mul_le_mul_right
  omega

/-- Each obstacle has a genuine encounter in each of the two consecutive
blocks. The original collision indices straddle their common cut, so the
corresponding trajectory points occur in the required chronological order. -/
theorem collisionWordPair_label_encounters [DecidableEq α]
    (word : List α) (alphabet : Finset α) (B j : ℕ)
    (properBound : ∀ subword : List α, subword <:+: word →
      ¬alphabet ⊆ subword.toFinset → subword.length ≤ B)
    (pair_mem : j < collisionWordPairCount word B) (a : α) (ha : a ∈ alphabet) :
    ∃ (r : ℕ) (hr : r < word.length) (s : ℕ) (hs : s < word.length),
      (2 * j) * (B + 1) ≤ r ∧ r < (2 * j + 1) * (B + 1) ∧
      (2 * j + 1) * (B + 1) ≤ s ∧ s < (2 * j + 2) * (B + 1) ∧
      word[r] = a ∧ word[s] = a := by
  obtain ⟨_, _, hc₁, hc₂⟩ := collisionWordPair_complete word alphabet B j properBound pair_mem
  obtain ⟨r, hr, hrlo, hrhi, hre⟩ := collisionWordBlock_member_index word B (2 * j) a
    (List.mem_toFinset.mp (hc₁ ha))
  obtain ⟨s, hs, hslo, hshi, hse⟩ := collisionWordBlock_member_index word B (2 * j + 1) a
    (List.mem_toFinset.mp (hc₂ ha))
  exact ⟨r, hr, s, hs, hrlo, hrhi, hslo, hshi, hre, hse⟩

/-- Exact Euclidean division records the unused suffix after all pairs. -/
theorem collisionWordPairCount_exact_remainder (word : List α) (B : ℕ) :
    word.length = collisionWordPairCount word B * (2 * (B + 1)) +
      word.length % (2 * (B + 1)) ∧
      word.length % (2 * (B + 1)) < 2 * (B + 1) := by
  constructor
  · simpa [collisionWordPairCount, Nat.mul_comm] using
      (Nat.div_add_mod word.length (2 * (B + 1))).symm
  · exact Nat.mod_lt _ (by omega)

/-- A geometric bound on the number of the constructed complete-encounter
pairs closes the word-length induction, including the final short suffix. -/
theorem collisionWord_length_le_of_pairCount_le (word : List α) (B T : ℕ)
    (pairBound : collisionWordPairCount word B ≤ T) :
    word.length ≤ (2 * T + 2) * (B + 1) := by
  obtain ⟨he, hr⟩ := collisionWordPairCount_exact_remainder word B
  have hm := Nat.mul_le_mul_right (2 * (B + 1)) pairBound
  nlinarith

/-- The scalar closing argument for the BFK encounter pairs. If each
comparison deficit is strictly greater than the sum of all path deficits,
while each is at most `K` times its own nonnegative path deficit, there are
strictly fewer than `K` pairs. This proof sums the inequalities, so no choice
of a minimizing pair or unproved equality case is needed. -/
theorem bfk_encounter_pair_card_lt {ι : Type*} (s : Finset ι)
    (nonempty : s.Nonempty) (alpha beta : ι → ℝ) (K : ℝ)
    (alpha_nonneg : ∀ i ∈ s, 0 ≤ alpha i)
    (path_bound : ∀ i ∈ s, (∑ j ∈ s, alpha j) < beta i)
    (comparison_bound : ∀ i ∈ s, beta i ≤ K * alpha i) :
    (s.card : ℝ) < K := by
  have ha : 0 ≤ ∑ i ∈ s, alpha i := Finset.sum_nonneg alpha_nonneg
  have hlt : (s.card : ℝ) * (∑ i ∈ s, alpha i) < ∑ i ∈ s, beta i := by
    simpa using Finset.sum_lt_sum_of_nonempty nonempty path_bound
  have hle : (∑ i ∈ s, beta i) ≤ K * (∑ i ∈ s, alpha i) := by
    simpa [Finset.mul_sum] using Finset.sum_le_sum comparison_bound
  have hpos : 0 < ∑ i ∈ s, alpha i := by
    by_contra h
    have hz : (∑ i ∈ s, alpha i) = 0 := by linarith
    rw [hz] at hlt hle
    simp only [mul_zero] at hlt hle
    linarith
  nlinarith

end Boltzmann.HardSphere
