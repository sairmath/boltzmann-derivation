module

public import Mathlib

/-!
# Collision-count bounds quoted by the paper

This file records the explicit numerical functions used in Appendix A and
Section 15. It does not assert the Burago-Ferleger-Kononenko theorem; that
result remains an explicit external input.
-/

@[expose] public section

namespace Boltzmann.HardSphere

/-- The ordinary hard-ball collision bound quoted in Section 15. -/
noncomputable def bFKCollisionBound (N : ℕ) : ℝ :=
  Real.rpow (32 * Real.rpow (N : ℝ) ((3 : ℝ) / 2)) (N ^ 2 : ℝ)

/-- The Appendix A bound after decomposing E-dynamics into pair-state intervals. -/
noncomputable def extendedCollisionBound (N : ℕ) : ℝ :=
  (Nat.choose N 2 : ℝ) * bFKCollisionBound N

/-- The function `G(q)` printed immediately before Proposition 15.2. -/
noncomputable def moleculeCollisionBound (q : ℕ) : ℝ :=
  (2 * q + 1 : ℝ) * (Nat.choose q 2 : ℝ) * bFKCollisionBound q

theorem bFKCollisionBound_nonneg (N : ℕ) : 0 ≤ bFKCollisionBound N := by
  unfold bFKCollisionBound
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow : 0 ≤ Real.rpow (N : ℝ) ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hN _
  exact Real.rpow_nonneg (mul_nonneg (by norm_num) hpow) _

theorem extendedCollisionBound_nonneg (N : ℕ) :
    0 ≤ extendedCollisionBound N := by
  unfold extendedCollisionBound
  exact mul_nonneg (Nat.cast_nonneg _) (bFKCollisionBound_nonneg N)

theorem moleculeCollisionBound_nonneg (q : ℕ) :
    0 ≤ moleculeCollisionBound q := by
  unfold moleculeCollisionBound
  exact mul_nonneg
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (bFKCollisionBound_nonneg q)

end Boltzmann.HardSphere
