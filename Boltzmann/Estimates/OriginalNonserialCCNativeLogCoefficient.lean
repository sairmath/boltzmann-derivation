module

public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.AssociatedTransport
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact native nonserial two-sphere logarithmic coefficient


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
page 82, (9.44)--(9.45), and the fixed-constant convention on page 14.
Four disjoint sign branches, each with Jacobian bound two, give the
coefficient eight. Each original positive scalar flux contributes at
most (2R)^2, and each original time window contributes exactly tau.
The two native sphere masses are finite by the existing Haar-to-sphere
instance, including the zero-sphere atoms in dimension two. Neither
mass is normalized or replaced by an assumed constant.

The fixed coefficient 128*S_F*S_G*tau^2 is absorbed into exactly one
additional logarithmic power. Both Cstar and upsilon remain real, and
the threshold is chosen from fixed reference normals and tau before
these exponents. This is the scalar conversion only; its source-bound
consumer must separately prove the four-branch integration inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCNativeLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal two-sphere, two-flux, two-clock coefficient loses only
one logarithmic power, without changing the real epsilon exponent. -/
theorem native_two_sphere_coefficient_le_log
    {d : ℕ} (refF refG : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let SF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ
      let SG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := 128 * SF.toReal * SG.toReal * (tau.1 : ℝ) ^ 2
      epsilon ≤ Real.exp (-(max 1 K)))
    (Cstar upsilon : ℝ) :
    let SF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ
    let SG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ
    8 * ENNReal.ofReal (epsilon ^ upsilon) * SF * SG *
        ENNReal.ofReal (2 * |Real.log epsilon| ^ Cstar) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤
      ENNReal.ofReal (epsilon ^ upsilon * |Real.log epsilon| ^ (4 * Cstar + 1)) := by
  let L := |Real.log epsilon|
  let SF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ
  let SG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := 128 * SF.toReal * SG.toReal * (tau.1 : ℝ) ^ 2
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have lower : max 1 K ≤ L :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans lower)
  have hRadius : 0 ≤ 2 * L ^ Cstar :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hL.le Cstar)
  have htau : 0 ≤ (tau.1 : ℝ) := tau.1.property
  have hepsilon : 0 ≤ epsilon ^ upsilon := Real.rpow_nonneg he.le upsilon
  have finiteF : SF ≠ ∞ := (measure_lt_top
    (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ).ne
  have finiteG : SG ≠ ∞ := (measure_lt_top
    (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ).ne
  have liftF : ENNReal.ofReal SF.toReal = SF := ENNReal.ofReal_toReal finiteF
  have liftG : ENNReal.ofReal SG.toReal = SG := ENNReal.ofReal_toReal finiteG
  have logPower : (L ^ Cstar) ^ 4 = L ^ (4 * Cstar) := by
    rw [← Real.rpow_mul_natCast hL.le Cstar 4]
    congr 1
    ring
  have coefficient :
      8 * epsilon ^ upsilon * SF.toReal * SG.toReal *
        (2 * L ^ Cstar) ^ 4 * (tau.1 : ℝ) ^ 2 =
      epsilon ^ upsilon * K * L ^ (4 * Cstar) := by
    rw [mul_pow, logPower]
    dsimp only [K]
    ring
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon) (K := K) (p := 4 * Cstar)
    he hepsilon hsmall
  have realBound : epsilon ^ upsilon * K * L ^ (4 * Cstar) ≤
      epsilon ^ upsilon * L ^ (4 * Cstar + 1) := by
    simpa only [Nat.sub_self, pow_zero, inv_one, one_mul] using absorbed
  change 8 * ENNReal.ofReal (epsilon ^ upsilon) * SF * SG *
    ENNReal.ofReal (2 * L ^ Cstar) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 ≤ _
  calc
    _ = ENNReal.ofReal (8 * epsilon ^ upsilon * SF.toReal * SG.toReal *
        (2 * L ^ Cstar) ^ 4 * (tau.1 : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hepsilon)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (pow_nonneg hRadius 4)),
        ENNReal.ofReal_mul (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hepsilon)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hepsilon)
          ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) hepsilon),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        liftF, liftG, ENNReal.ofReal_pow hRadius, ENNReal.ofReal_pow htau]
      norm_num
    _ = ENNReal.ofReal (epsilon ^ upsilon * K * L ^ (4 * Cstar)) := by
      rw [coefficient]
    _ ≤ _ := ENNReal.ofReal_le_ofReal realBound

end

end Boltzmann.Molecule.OriginalNonserialCCNativeLogCoefficient
