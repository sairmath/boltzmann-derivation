module

public import Boltzmann.HardSphere.NativePerpendicularBallVolume
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.AssociatedTransport

/-!
# Exact native perpendicular-ball logarithmic absorption



Locked arXiv:2408.07818v3, P9.3(2), Case 1, printed page 80,
after (9.34), with the fixed-constant small-epsilon convention.

The two native perpendicular balls have literal radius
`2 * |log epsilon| ^ Cstar`. Their exact dimension is `d - 1`, and their
reference unit-ball volume is finite by the existing intrinsic volume
theorem. The squared radius coefficient and the two original layer widths
give the displayed fixed constant K. One application of the existing
coefficient absorber adds exactly one real logarithmic power.

Both Cstar and upsilon remain arbitrary real numbers. No exponent is
rounded or replaced by a maximum. No source, density, physical-fiber or
supplied volume-finiteness premise is used; this numerical result is for
the literal coefficient in the actual opposed C/C native density bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCNativeLogCoefficient

open MeasureTheory HardSphere.NativePerpendicularBallVolume
open scoped ENNReal

noncomputable section

/-- The exact squared native ball-volume and time-window coefficient is
absorbed at a threshold fixed before either real exponent. -/
theorem native_ball_coefficient_le_log
    {d : ℕ} (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let K : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
      epsilon ≤ Real.exp (-(max 1 K)))
    (Cstar upsilon : ℝ) :
    let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * |Real.log epsilon| ^ Cstar))
    ENNReal.ofReal (epsilon ^ upsilon) * V ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)) := by
  let L := |Real.log epsilon|
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 1)
  let K : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * L ^ Cstar))
  let A : ℝ := (2 * L ^ Cstar) ^ (d - 1) * unitVolume.toReal
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have lower : max 1 K ≤ L :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hL : 0 < L :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans lower)
  have radiusNonnegative : 0 ≤ 2 * L ^ Cstar :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le Cstar)
  have unitFinite : unitVolume ≠ ∞ := (volume_closedBall_lt_top omega0 1).ne
  have unitLift : ENNReal.ofReal unitVolume.toReal = unitVolume :=
    ENNReal.ofReal_toReal unitFinite
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg radiusNonnegative _) ENNReal.toReal_nonneg
  have htau : 0 ≤ (tau.1 : ℝ) := tau.1.property
  have hepsilon : 0 ≤ epsilon ^ upsilon := Real.rpow_nonneg he.le upsilon
  have volumeLift : V = ENNReal.ofReal A := by
    calc
      _ = ENNReal.ofReal ((2 * L ^ Cstar) ^ (d - 1)) * unitVolume :=
        volume_closedBall_eq_radius_pow_mul_reference_unit omega0 omega0 radiusNonnegative
      _ = _ := by
        rw [ENNReal.ofReal_mul (pow_nonneg radiusNonnegative _), unitLift]
  have logPower : ((L ^ Cstar) ^ (d - 1)) ^ 2 =
      L ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar) := by
    rw [← Real.rpow_mul_natCast hL.le Cstar (d - 1),
      ← Real.rpow_mul_natCast hL.le (Cstar * ((d - 1 : ℕ) : ℝ)) 2]
    congr 1
    ring
  have coefficient : A ^ 2 * (tau.1 : ℝ) ^ 2 =
      K * L ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar) := by
    calc
      _ = (((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2) *
          ((L ^ Cstar) ^ (d - 1)) ^ 2 := by
        dsimp only [A]
        rw [mul_pow (2 : ℝ) (L ^ Cstar) (d - 1)]
        ring
      _ = _ := by rw [logPower]
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon) (K := K)
    (p := 2 * ((d - 1 : ℕ) : ℝ) * Cstar) he hepsilon hsmall
  have realBound : epsilon ^ upsilon * K * L ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar) ≤
      epsilon ^ upsilon * L ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1) := by
    simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed
  change ENNReal.ofReal (epsilon ^ upsilon) * V ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤ _
  calc
    _ = ENNReal.ofReal (epsilon ^ upsilon * A ^ 2 * (tau.1 : ℝ) ^ 2) := by
      rw [volumeLift, ENNReal.ofReal_mul (mul_nonneg hepsilon (sq_nonneg A)),
        ENNReal.ofReal_mul hepsilon, ENNReal.ofReal_pow hA, ENNReal.ofReal_pow htau]
    _ = ENNReal.ofReal
        (epsilon ^ upsilon * K * L ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar)) := by
      congr 1
      calc
        _ = epsilon ^ upsilon * (A ^ 2 * (tau.1 : ℝ) ^ 2) := by ring
        _ = _ := by rw [coefficient]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal realBound

end

end Boltzmann.Molecule.OpposedCCNativeLogCoefficient
