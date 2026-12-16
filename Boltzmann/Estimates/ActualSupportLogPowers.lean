module

public import Boltzmann.Estimates.TwoParticle
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact real logarithmic powers in the elementary source bounds

Locked source: arXiv:2408.07818v3,
Proposition 9.1(3)--(4), equations (9.7) and (9.9), printed pages 75--77;
the enlargement and small-epsilon convention is on printed page 14.

These are numeric conversions of the already explicit support-box bounds,
not new source identities or measure/norm assumptions. The existing
Euclidean ball constant is reused. Position and velocity support exponents
remain arbitrary REAL numbers, with a strictly positive logarithmic base.
No exponent is rounded and the original inverse epsilon power is unchanged.

For the full atom the exact coefficient is 2 * width * sphereMass * c^3,
and the exponent is d*Cx + (2*d+1)*Cv. For the empty end they are c^2 and
d*(Cx+Cv). The sphere mass is not normalized. A fixed coefficient K is
absorbed by enlarging only the logarithmic exponent by one, at the explicit
threshold epsilon <= exp(-max 1 K). In a uniform application K is fixed
before varying epsilon and the input test; an epsilon-dependent time width
requires its own uniform bound. No ambient-AE transport is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSupportLogPowers

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem closedBall_rpow_volume {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (center : Position d) (exponent : ℝ) :
    (volume (Metric.closedBall center (L ^ exponent))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal *
        L ^ ((d : ℝ) * exponent) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d) center (L ^ exponent), Fintype.card_fin]
  change ((ENNReal.ofReal (L ^ exponent)) ^ d *
    Estimates.euclideanBallVolumeConstant d).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le exponent),
    ← Real.rpow_mul_natCast hL.le exponent d, mul_comm exponent (d : ℝ)]
  exact mul_comm _ _

/-- The literal full-atom phase-box bound, including its speed sum,
time width, unnormalized sphere and SAME inverse epsilon factor, has this
exact real logarithmic exponent and explicit coefficient. -/
theorem full_support_factor_eq_log_power
    {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (epsilon B width Cx Cv : ℝ) (center : Position d) :
    (epsilon ^ (d - 1))⁻¹ * B * (L ^ Cv + L ^ Cv) * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall center (L ^ Cx))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (epsilon ^ (d - 1))⁻¹ * B *
        (2 * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
        L ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) := by
  simp only [closedBall_rpow_volume hd hL]
  have powerProduct :
      L ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) =
        L ^ Cv * L ^ ((d : ℝ) * Cx) *
          L ^ ((d : ℝ) * Cv) * L ^ ((d : ℝ) * Cv) := by
    have exponentEq : (d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv =
        ((Cv + (d : ℝ) * Cx) + (d : ℝ) * Cv) + (d : ℝ) * Cv := by ring
    rw [exponentEq]
    simp only [Real.rpow_add hL]
  rw [powerProduct]
  ring

/-- The literal empty-end phase-box bound has the exact exponent
d*(Cx+Cv), reusing the same ball constant and inverse epsilon factor. -/
theorem empty_support_factor_eq_log_power
    {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (epsilon B Cx Cv : ℝ) (center : Position d) :
    (epsilon ^ (d - 1))⁻¹ *
        (B * (volume (Metric.closedBall center (L ^ Cx))).toReal *
          (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal) =
      (epsilon ^ (d - 1))⁻¹ * B *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 2 *
        L ^ ((d : ℝ) * (Cx + Cv)) := by
  simp only [closedBall_rpow_volume hd hL]
  rw [show (d : ℝ) * (Cx + Cv) = (d : ℝ) * Cx + (d : ℝ) * Cv by ring,
    Real.rpow_add hL]
  ring

/-- At a threshold chosen after the fixed finite coefficient K, absorb
that coefficient into ONE additional logarithmic power without changing
the inverse epsilon power or the test-size factor. No integer support
exponent or loss in the epsilon exponent is used. -/
theorem same_epsilon_factor_log_coefficient_absorption
    {d : ℕ} {epsilon B K p : ℝ} (he : 0 < epsilon) (hB : 0 ≤ B)
    (hsmall : epsilon ≤ Real.exp (-(max 1 K))) :
    (epsilon ^ (d - 1))⁻¹ * B * K * |Real.log epsilon| ^ p ≤
      (epsilon ^ (d - 1))⁻¹ * B * |Real.log epsilon| ^ (p + 1) := by
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have log_positive : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have coefficient_le : K ≤ |Real.log epsilon| :=
    (le_max_right 1 K).trans max_le_log
  have absorbed : K * |Real.log epsilon| ^ p ≤ |Real.log epsilon| ^ (p + 1) := by
    rw [Real.rpow_add_one log_positive.ne']
    calc
      _ ≤ |Real.log epsilon| * |Real.log epsilon| ^ p :=
        mul_le_mul_of_nonneg_right coefficient_le (Real.rpow_nonneg (abs_nonneg _) p)
      _ = _ := mul_comm _ _
  calc
    _ = ((epsilon ^ (d - 1))⁻¹ * B) * (K * |Real.log epsilon| ^ p) := by ring
    _ ≤ ((epsilon ^ (d - 1))⁻¹ * B) * |Real.log epsilon| ^ (p + 1) :=
      mul_le_mul_of_nonneg_left absorbed
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg he.le _)) hB)

end

end Boltzmann.Molecule.ActualSupportLogPowers
