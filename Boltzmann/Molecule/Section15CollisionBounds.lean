module

public import Boltzmann.HardSphere.CollisionBounds

/-!
# Monotonicity of the original Section 15 collision constants

Locked source: arXiv:2408.07818v3, Proposition 15.2 and footnote 17,
printed page 179. The numerical functions are the existing exact functions
in `HardSphere.CollisionBounds`; no enlarged or replacement bound is used.
These lemmas justify replacing the number of active particles by its upper
bound `q`. They do not assert a dynamics restriction theorem or BFK itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- The quoted ordinary BFK numerical expression is at least one,
including its totalized value at zero. -/
theorem section15_one_le_bFKCollisionBound (n : ℕ) :
    1 ≤ bFKCollisionBound n := by
  by_cases hn : n = 0
  · subst n
    norm_num [bFKCollisionBound]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hr : 1 ≤ Real.rpow (n : ℝ) ((3 : ℝ) / 2) :=
    Real.one_le_rpow hn1 (by norm_num)
  unfold bFKCollisionBound
  exact Real.one_le_rpow (by linarith) (sq_nonneg _)

/-- Monotonicity of the exact ordinary BFK expression on natural particle counts. -/
theorem section15_bFKCollisionBound_mono : Monotone bFKCollisionBound := by
  intro n q hnq
  by_cases hn : n = 0
  · subst n
    simpa [bFKCollisionBound] using section15_one_le_bFKCollisionBound q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hnqr : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have baseMono : 32 * Real.rpow (n : ℝ) ((3 : ℝ) / 2) ≤
      32 * Real.rpow (q : ℝ) ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hn0 hnqr (by norm_num)) (by norm_num)
  have baseNonneg : 0 ≤ 32 * Real.rpow (n : ℝ) ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hn0 _)
  have qPower : 1 ≤ Real.rpow (q : ℝ) ((3 : ℝ) / 2) :=
    Real.one_le_rpow (hn1.trans hnqr) (by norm_num)
  have exponentMono : (n : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
  unfold bFKCollisionBound
  exact (Real.rpow_le_rpow baseNonneg baseMono (sq_nonneg _)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) exponentMono)

/-- Footnote 17's pair factor is retained under restriction to fewer particles. -/
theorem section15_extendedCollisionBound_mono : Monotone extendedCollisionBound := by
  intro n q hnq
  unfold extendedCollisionBound
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_choose 2 hnq)
    (section15_bFKCollisionBound_mono hnq) (bFKCollisionBound_nonneg n)
    (Nat.cast_nonneg _)

/-- The original `G(q)` is exactly the interval count times the extended bound. -/
theorem section15_moleculeCollisionBound_eq (q : ℕ) :
    moleculeCollisionBound q = (2 * q + 1 : ℝ) * extendedCollisionBound q := by
  unfold moleculeCollisionBound extendedCollisionBound
  ring

/-- Monotonicity of the printed `G`, without any change to its constants. -/
theorem section15_moleculeCollisionBound_mono : Monotone moleculeCollisionBound := by
  intro n q hnq
  rw [section15_moleculeCollisionBound_eq, section15_moleculeCollisionBound_eq]
  have hnqr : (n : ℝ) ≤ q := by exact_mod_cast hnq
  exact mul_le_mul (by linarith) (section15_extendedCollisionBound_mono hnq)
    (extendedCollisionBound_nonneg n) (by positivity)

/-- Summing the original subsystem bound over at most `2q+1` pieces yields
the printed constant. This is only the arithmetic step of Proposition 15.2. -/
theorem section15_sum_extendedCollisionBound_le {ι : Type*}
    (s : Finset ι) (q : ℕ) (particles : ι → ℕ) (counts : ι → ℕ)
    (intervals : s.card ≤ 2 * q + 1)
    (active : ∀ i ∈ s, particles i ≤ q)
    (bfk : ∀ i ∈ s, (counts i : ℝ) ≤ extendedCollisionBound (particles i)) :
    (∑ i ∈ s, (counts i : ℝ)) ≤ moleculeCollisionBound q := by
  calc
    (∑ i ∈ s, (counts i : ℝ)) ≤ ∑ _i ∈ s, extendedCollisionBound q := by
      apply Finset.sum_le_sum
      intro i hi
      exact (bfk i hi).trans (section15_extendedCollisionBound_mono (active i hi))
    _ = (s.card : ℝ) * extendedCollisionBound q := by simp
    _ ≤ (2 * q + 1 : ℝ) * extendedCollisionBound q := by
      apply mul_le_mul_of_nonneg_right _ (extendedCollisionBound_nonneg q)
      exact_mod_cast intervals
    _ = moleculeCollisionBound q := (section15_moleculeCollisionBound_eq q).symm

end Boltzmann.HardSphere
