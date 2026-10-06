module

public import Boltzmann.Estimates.ActualSupportLogPowers
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Exact native clock coefficients and their finite logarithmic product

UNCOMPILED scratch draft.

This is the literal coefficient of the actual current-window O/C bounds:
speed sum 2*L, interval length 2*epsilon^u, the unnormalized collision
sphere, and the velocity closed ball, with L = |log epsilon|^Cv.
An explicit dimension-only threshold is imposed before all real exponents
and finite families. One additional logarithmic power absorbs the exact
constant 4*sphereMass*ballConstant; no inverse epsilon power is inserted.

This numeric consumer does not supply future-window propagation, trace
finiteness, goodCount, a uniform terminal bound or a physical operation word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockCoefficientProduct

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem clock_factor_toReal
    {d : ℕ} (hd : 0 < d) {epsilon T : ℝ}
    (he : 0 < epsilon) (hT : 0 < T) (u Cv : ℝ) :
    (ENNReal.ofReal (2 * T ^ Cv) * ENNReal.ofReal (2 * epsilon ^ u) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) (T ^ Cv))).toReal =
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal) *
        epsilon ^ u * T ^ (((d : ℝ) + 1) * Cv) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have ballVolume :
      (volume (Metric.closedBall (0 : Velocity d) (T ^ Cv))).toReal =
        (euclideanBallVolumeConstant d).toReal * T ^ ((d : ℝ) * Cv) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (T ^ Cv),
      Fintype.card_fin]
    change ((ENNReal.ofReal (T ^ Cv)) ^ d *
      euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le Cv),
      ← Real.rpow_mul_natCast hT.le Cv d, mul_comm Cv (d : ℝ)]
    exact mul_comm _ _
  have exponent : ((d : ℝ) + 1) * Cv = Cv + (d : ℝ) * Cv := by ring
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg hT.le Cv)),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg he.le u))]
  rw [ballVolume, exponent, Real.rpow_add hT]
  ring

/-- The exact native ENNReal coefficient is bounded by epsilon^u times
one explicit real logarithmic power. The small-epsilon threshold depends
only on dimension, before the arbitrary real u and Cv are supplied. -/
theorem clock_coefficient_le_log_power
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal))))
    (u Cv : ℝ) :
    ENNReal.ofReal (2 * |Real.log epsilon| ^ Cv) *
        ENNReal.ofReal (2 * epsilon ^ u) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)) ≤
      ENNReal.ofReal (epsilon ^ u *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  let K := 4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (euclideanBallVolumeConstant d).toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have finite :
      ENNReal.ofReal (2 * |Real.log epsilon| ^ Cv) *
        ENNReal.ofReal (2 * epsilon ^ u) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
  apply (ENNReal.toReal_le_toReal finite ENNReal.ofReal_ne_top).mp
  rw [clock_factor_toReal hd he hlog,
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg he.le u)
      (Real.rpow_nonneg (abs_nonneg _) _))]
  have absorbed := Molecule.ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ u) (K := K) (p := ((d : ℝ) + 1) * Cv)
    he (Real.rpow_nonneg he.le u) hsmall
  calc
    _ = epsilon ^ u * K * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv) := by
      dsimp only [K]
      ring
    _ ≤ _ := by
      simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed

/-- Multiply any finite family of the SAME native coefficients. The
epsilon exponent is exactly the sum of the real window exponents and the
logarithmic exponent is exactly count*((d+1)*Cv+1). The empty family has
both products equal to one. No trace or finite-tail hypothesis occurs. -/
theorem clock_coefficient_prod_le_log_power
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal))))
    (count : ℕ) (u : Fin count → ℝ) (Cv : ℝ) :
    (∏ i : Fin count,
      (ENNReal.ofReal (2 * |Real.log epsilon| ^ Cv) *
        ENNReal.ofReal (2 * epsilon ^ u i) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)))) ≤
      ENNReal.ofReal (epsilon ^ (∑ i : Fin count, u i) *
        |Real.log epsilon| ^ ((count : ℝ) * (((d : ℝ) + 1) * Cv + 1))) := by
  classical
  calc
    _ ≤ ∏ i : Fin count, ENNReal.ofReal (epsilon ^ u i *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) :=
      Finset.prod_le_prod' (fun i _ => clock_coefficient_le_log_power hd he hsmall (u i) Cv)
    _ = ENNReal.ofReal (∏ i : Fin count, (epsilon ^ u i *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1))) :=
      (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (Real.rpow_nonneg he.le (u i))
          (Real.rpow_nonneg (abs_nonneg _) _))).symm
    _ = _ := by
      congr 1
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos he u Finset.univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.rpow_mul_natCast (abs_nonneg _) _ count,
        mul_comm (((d : ℝ) + 1) * Cv + 1) (count : ℝ)]

end

end Boltzmann.Estimates.ActualClockCoefficientProduct
