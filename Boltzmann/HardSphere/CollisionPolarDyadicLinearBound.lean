module

public import Boltzmann.HardSphere.CollisionPolarDyadicSlices

/-!
# A linear finite-depth bound for the actual polar inverse integral

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step following (9.28),
complete printed pages 78--79.

In dimension at least two, q^(d-1) <= q for each actual dyadic width
q in (0,1]. Thus the native cap coefficient is bounded by D*q with
D=d*2*2^(d-1). Consecutive dyadic widths have exact ratio two, so every
shell summand from the proved finite inverse-angle integral is at most
2*D*C. This gives a bound linear in the finite depth N.

Only finite, strictly positive dyadic widths are canceled. Neither V nor
C is assumed finite or nonzero; N=0 and every ENNReal boundary case are
retained. No epsilon rounding, infinite dyadic limit, logarithmic asymptotic,
additional cap premise, source-measure identity or P9.3 closure is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.CollisionPolarDyadicLinearBound

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem cap_factor_le_linear
    {d : ℕ} (hd : 2 ≤ d) (q : ℝ) (hq : q ≤ 1) :
    (d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q) ^ (d - 1) ≤
      ((d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)) * ENNReal.ofReal q := by
  have exponent_nonzero : d - 1 ≠ 0 := by omega
  have q_le_one : ENNReal.ofReal q ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have power_bound : ENNReal.ofReal q ^ (d - 1) ≤ ENNReal.ofReal q :=
    pow_le_of_le_one bot_le q_le_one exponent_nonzero
  calc
    _ = ((d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)) *
        ENNReal.ofReal q ^ (d - 1) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      norm_num only [ENNReal.ofReal_ofNat]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := mul_le_mul_right power_bound _

/-- Compress the exact finite cap-and-shell expression into a bound
linear in dyadic depth, without a finiteness assumption on V or C. -/
theorem finite_dyadic_bound_le_linear
    {d : ℕ} (hd : 2 ≤ d) (V C : ℝ≥0∞) (N : ℕ) :
    let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    V * ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q N) ^ (d - 1)) +
      ∑ k ∈ Finset.range N,
        (C * (ENNReal.ofReal (q (k + 1)))⁻¹) *
          ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)) ≤
      D * (V * ENNReal.ofReal (q N) + (2 : ℝ≥0∞) * (N : ℝ≥0∞) * C) := by
  let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let factor : ℕ → ℝ≥0∞ := fun k =>
    (d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)
  have q_positive (k : ℕ) : 0 < q k := by
    dsimp only [q]
    positivity
  have q_le_one (k : ℕ) : q k ≤ 1 := by
    have denominator_positive : 0 < (2 : ℝ) ^ k := by positivity
    exact (inv_le_one₀ denominator_positive).mpr (one_le_pow₀ (by norm_num))
  have q_double (k : ℕ) : q k = 2 * q (k + 1) := by
    dsimp only [q]
    rw [pow_succ, mul_inv_rev, ← mul_assoc]
    norm_num
  have ofReal_double (k : ℕ) :
      ENNReal.ofReal (q k) = (2 : ℝ≥0∞) * ENNReal.ofReal (q (k + 1)) := by
    rw [q_double k, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have consecutive_ratio (k : ℕ) :
      (ENNReal.ofReal (q (k + 1)))⁻¹ * ENNReal.ofReal (q k) = (2 : ℝ≥0∞) := by
    have width_nonzero : ENNReal.ofReal (q (k + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (q_positive (k + 1))).ne'
    rw [ofReal_double k]
    calc
      _ = (2 : ℝ≥0∞) *
          ((ENNReal.ofReal (q (k + 1)))⁻¹ * ENNReal.ofReal (q (k + 1))) := by
        ac_rfl
      _ = 2 := by
        rw [ENNReal.inv_mul_cancel width_nonzero ENNReal.ofReal_ne_top, mul_one]
  have factor_bound (k : ℕ) : factor k ≤ D * ENNReal.ofReal (q k) :=
    cap_factor_le_linear hd (q k) (q_le_one k)
  have shell_bound (k : ℕ) :
      (C * (ENNReal.ofReal (q (k + 1)))⁻¹) * factor k ≤ D * (2 * C) := by
    calc
      _ ≤ (C * (ENNReal.ofReal (q (k + 1)))⁻¹) *
          (D * ENNReal.ofReal (q k)) :=
        mul_le_mul_right (factor_bound k) _
      _ = D * (C *
          ((ENNReal.ofReal (q (k + 1)))⁻¹ * ENNReal.ofReal (q k))) := by
        ac_rfl
      _ = D * (2 * C) := by
        rw [consecutive_ratio k]
        ac_rfl
  calc
    V * factor N + ∑ k ∈ Finset.range N,
        (C * (ENNReal.ofReal (q (k + 1)))⁻¹) * factor k ≤
      V * (D * ENNReal.ofReal (q N)) + ∑ _k ∈ Finset.range N, D * (2 * C) :=
        add_le_add (mul_le_mul_right (factor_bound N) V)
          (Finset.sum_le_sum (fun k _ => shell_bound k))
    _ = D * (V * ENNReal.ofReal (q N) + (2 : ℝ≥0∞) * (N : ℝ≥0∞) * C) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
      simp only [mul_assoc, mul_left_comm, mul_comm, add_comm]

/-- The actual collision-sphere inverse-angle integral has a finite-depth
bound linear in N. No finiteness assumption on V or C is required. -/
theorem lintegral_min_inv_perpendicular_le_linear_dyadic
    {d : ℕ} (hd : 2 ≤ d) (axis : CollisionNormal d)
    (V C : ℝ≥0∞) (N : ℕ) :
    let qN : ℝ := ((2 : ℝ) ^ N)⁻¹
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let s : CollisionNormal d → ℝ := fun omega =>
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ • (axis : Velocity d)‖
    (∫⁻ omega, min V (C * (ENNReal.ofReal (s omega))⁻¹)
      ∂collisionSphereMeasure d) ≤
      D * (V * ENNReal.ofReal qN + (2 : ℝ≥0∞) * (N : ℝ≥0∞) * C) := by
  have positive_dimension : 0 < d := by omega
  exact (CollisionPolarDyadicSlices.lintegral_min_inv_perpendicular_le_finite_dyadic
    positive_dimension axis V C N).trans (finite_dyadic_bound_le_linear hd V C N)

end

end Boltzmann.HardSphere.CollisionPolarDyadicLinearBound
