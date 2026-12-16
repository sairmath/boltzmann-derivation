module

public import Boltzmann.HardSphere.NativePerpendicularBallVolume
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.AssociatedTransport
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact original cross-bottom native logarithmic coefficient


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
after (9.40), with the fixed-constant convention on printed page 14.
The actual coefficient contains one intrinsic perpendicular ball of
radius 2*|log epsilon|^Cstar, one native perpendicular unit-sphere mass,
the squared alpha cutoff and two original layer widths. Native ball
scaling has the exact natural exponent d-1, while Cstar remains real.

Both native masses are finite by their existing intrinsic measure APIs;
neither is normalized or supplied as a hypothesis. Their fixed constant
is absorbed into exactly one additional real logarithmic power at a
threshold chosen before Cstar and upsilon. The separate Case 2 threshold
epsilon <= 1/64 is not needed for this scalar conversion. No source,
support, density or prescribed-physical-fiber assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomNativeLogCoefficient

open MeasureTheory HardSphere.NativePerpendicularBallVolume
open scoped ENNReal

noncomputable section

/-- The exact native ball, height-sphere, alpha and time coefficient is
absorbed into one additional logarithmic power, with both exponents real. -/
theorem native_ball_sphere_coefficient_le_log
    {d : ℕ} (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 *
        (tau.1 : ℝ) ^ 2
      epsilon ≤ Real.exp (-(max 1 K)))
    (Cstar upsilon : ℝ) :
    let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * |Real.log epsilon| ^ Cstar))
    let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
    ENNReal.ofReal (epsilon ^ upsilon) * V * S *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 2 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) := by
  let L := |Real.log epsilon|
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 1)
  let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 *
    (tau.1 : ℝ) ^ 2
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
  have sphereFinite : S ≠ ∞ :=
    (measure_lt_top
      (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ).ne
  have unitLift : ENNReal.ofReal unitVolume.toReal = unitVolume :=
    ENNReal.ofReal_toReal unitFinite
  have sphereLift : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal sphereFinite
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg radiusNonnegative _) ENNReal.toReal_nonneg
  have htau : 0 ≤ (tau.1 : ℝ) := tau.1.property
  have hepsilon : 0 ≤ epsilon ^ upsilon := Real.rpow_nonneg he.le upsilon
  have volumeLift : V = ENNReal.ofReal A := by
    calc
      _ = ENNReal.ofReal ((2 * L ^ Cstar) ^ (d - 1)) * unitVolume :=
        volume_closedBall_eq_radius_pow_mul_reference_unit omega0 omega0 radiusNonnegative
      _ = _ := by
        rw [ENNReal.ofReal_mul (pow_nonneg radiusNonnegative _), unitLift]
  have logPower : (L ^ Cstar) ^ (d - 1) * (L ^ Cstar) ^ 2 =
      L ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar) := by
    rw [← Real.rpow_mul_natCast hL.le Cstar (d - 1),
      ← Real.rpow_mul_natCast hL.le Cstar 2, ← Real.rpow_add hL]
    congr 1
    ring
  have coefficient : A * S.toReal * (2 * L ^ Cstar) ^ 2 * (tau.1 : ℝ) ^ 2 =
      K * L ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar) := by
    calc
      _ = ((2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2) *
          ((L ^ Cstar) ^ (d - 1) * (L ^ Cstar) ^ 2) := by
        dsimp only [A]
        rw [mul_pow (2 : ℝ) (L ^ Cstar) (d - 1), mul_pow (2 : ℝ) (L ^ Cstar) 2]
        ring
      _ = _ := by rw [logPower]
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon) (K := K)
    (p := (((d - 1 : ℕ) : ℝ) + 2) * Cstar) he hepsilon hsmall
  have realBound : epsilon ^ upsilon * K *
        L ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar) ≤
      epsilon ^ upsilon * L ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) := by
    simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed
  change ENNReal.ofReal (epsilon ^ upsilon) * V * S *
    ENNReal.ofReal (2 * L ^ Cstar) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤ _
  calc
    _ = ENNReal.ofReal
        (epsilon ^ upsilon * A * S.toReal * (2 * L ^ Cstar) ^ 2 * (tau.1 : ℝ) ^ 2) := by
      rw [volumeLift,
        ENNReal.ofReal_mul (mul_nonneg
          (mul_nonneg (mul_nonneg hepsilon hA) ENNReal.toReal_nonneg) (sq_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hepsilon hA) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg hepsilon hA), ENNReal.ofReal_mul hepsilon,
        sphereLift, ENNReal.ofReal_pow radiusNonnegative, ENNReal.ofReal_pow htau]
    _ = ENNReal.ofReal
        (epsilon ^ upsilon * K * L ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar)) := by
      congr 1
      calc
        _ = epsilon ^ upsilon * (A * S.toReal * (2 * L ^ Cstar) ^ 2 * (tau.1 : ℝ) ^ 2) := by
          ring
        _ = _ := by rw [coefficient]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal realBound

end

end Boltzmann.Molecule.OriginalCrossBottomNativeLogCoefficient
