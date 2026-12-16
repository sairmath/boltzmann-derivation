module

public import Boltzmann.HardSphere.BFKCollisionInduction
public import Boltzmann.HardSphere.CollisionBounds

/-!
# Comparison with the paper's explicit BFK collision bound

The complete-encounter geometry yields fewer than
`(1 + 4 N sqrt(N))^2` block pairs. This coefficient is at most `32 N^3`.
The finite-alphabet recurrence for `choose N 2` possible pairs then lies below
the explicit bound already recorded in `CollisionBounds`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- The actual geometric complete-pair coefficient has a simple integral
upper bound, uniformly for all positive particle counts. -/
theorem bfk_geometric_pair_coefficient_le (N : ℕ) (hN : 1 ≤ N) :
    (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 ≤ 32 * (N : ℝ) ^ 3 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hx
  have hu : 1 ≤ (N : ℝ) * Real.sqrt N := by nlinarith
  have hu0 : 0 ≤ (N : ℝ) * Real.sqrt N := by positivity
  have he : ((N : ℝ) * Real.sqrt N) ^ 2 = (N : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hx0]
    ring
  have hle : 1 + 4 * ((N : ℝ) * Real.sqrt N) ≤
      5 * ((N : ℝ) * Real.sqrt N) := by linarith
  have hh := mul_self_le_mul_self (by positivity :
    0 ≤ 1 + 4 * ((N : ℝ) * Real.sqrt N)) hle
  nlinarith [sq_nonneg ((N : ℝ) * Real.sqrt N)]

/-- Exact square of the paper's base, retaining its real exponent `3/2`. -/
theorem bfk_paper_base_sq (N : ℕ) :
    (32 * Real.rpow (N : ℝ) ((3 : ℝ) / 2)) ^ 2 = 1024 * (N : ℝ) ^ 3 := by
  have he : (Real.rpow (N : ℝ) ((3 : ℝ) / 2)) ^ 2 = (N : ℝ) ^ 3 := by
    have hp := Real.rpow_mul_natCast (x := (N : ℝ)) (Nat.cast_nonneg N) ((3 : ℝ) / 2) 2
    norm_num at hp
    exact hp.symm
  rw [mul_pow, he]
  norm_num

/-- Twice the number of unordered distinct particle pairs is no larger than
the square of the particle count. -/
theorem twice_choose_two_le_sq (N : ℕ) : 2 * Nat.choose N 2 ≤ N ^ 2 := by
  rw [Nat.choose_two_right]
  have hd := Nat.div_mul_le_self (N * (N - 1)) 2
  have hm := Nat.mul_le_mul_left N (Nat.sub_le N 1)
  nlinarith

/-- The collision recurrence, with the concrete geometric pair bound,
fits below the exact real-valued BFK bound already used by the project. -/
theorem bfkCollisionRecurrence_le_bFKCollisionBound_of_two_le
    (N : ℕ) (hN : 2 ≤ N) :
    (bfkCollisionRecurrence (32 * N ^ 3) (Nat.choose N 2) : ℝ) ≤
      bFKCollisionBound N := by
  let base : ℝ := 32 * Real.rpow (N : ℝ) ((3 : ℝ) / 2)
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcub : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hx
  have hbase0 : 0 ≤ base := by
    dsimp [base]
    positivity
  have hsquare : base ^ 2 = 1024 * (N : ℝ) ^ 3 := bfk_paper_base_sq N
  have hbase : 1 ≤ base := by nlinarith
  have hcoeff : ((2 * (32 * N ^ 3) + 3 : ℕ) : ℝ) ≤ base ^ 2 := by
    push_cast
    nlinarith
  have hpow : (((2 * (32 * N ^ 3) + 3) ^ Nat.choose N 2 : ℕ) : ℝ) ≤
      (base ^ 2) ^ Nat.choose N 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hcoeff _
  have hexp : (base ^ 2) ^ Nat.choose N 2 ≤ base ^ (N ^ 2) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hbase (twice_choose_two_le_sq N)
  have hrec : (bfkCollisionRecurrence (32 * N ^ 3) (Nat.choose N 2) : ℝ) <
      (((2 * (32 * N ^ 3) + 3) ^ Nat.choose N 2 : ℕ) : ℝ) := by
    exact_mod_cast bfkCollisionRecurrence_lt_pow (32 * N ^ 3) (Nat.choose N 2)
  have hfinal := le_trans (le_trans hrec.le hpow) hexp
  have hbound : bFKCollisionBound N = base ^ (N ^ 2) := by
    change Real.rpow base ((N : ℝ) ^ 2) = base ^ (N ^ 2)
    rw [← Nat.cast_pow]
    exact Real.rpow_natCast base (N ^ 2)
  rw [hbound]
  exact hfinal

/-- The numerical comparison also covers the empty and one-particle cases,
whose collision alphabets are empty. -/
theorem bfkCollisionRecurrence_le_bFKCollisionBound (N : ℕ) :
    (bfkCollisionRecurrence (32 * N ^ 3) (Nat.choose N 2) : ℝ) ≤
      bFKCollisionBound N := by
  by_cases hN : 2 ≤ N
  · exact bfkCollisionRecurrence_le_bFKCollisionBound_of_two_le N hN
  · have hc : Nat.choose N 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simpa [hc] using bFKCollisionBound_nonneg N

end Boltzmann.HardSphere
