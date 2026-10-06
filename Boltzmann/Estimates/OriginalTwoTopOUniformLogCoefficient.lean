module

public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
public import Boltzmann.HardSphere.OriginalShortTimeLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Uniform logarithmic comparison for the literal two-top O coefficients

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79, with the fixed-constant convention on page 14.

This is a numerical B=1 bound for the exact native high/half/small/short
coefficient sum of the two-top O source. Its high and half terms coincide
algebraically with the existing incoming numerical coefficients. Their
proved common majorant is reused, with its nonnegative old small-ball term
only serving as numerical padding. No source orientations are compared.

The new transverse small term is bounded explicitly by a fixed constant
times R^2, and the original short term uses the existing native ball bound.
For arbitrary real Cstar, R^2 is controlled by the real logarithmic power
((d+1)*max(0,Cstar)+1). One scalar absorption yields coefficient one at p+2.
The explicit threshold depends only on d, ellHi and tau, and precedes the
gain exponent, support exponent and endpoint phases. Both endpoint speed
bounds remain hypotheses here; an actual-source consumer must derive them.

No source, L1, fixed-boundary identity, ambient essential-input bound,
physical Delta correspondence or complete Proposition 9.3 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.OriginalTwoTopOUniformLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal B=1 native O coefficient sum has a coefficient-one bound
at a threshold depending only on the fixed dimension, layer ceiling and
width. This purely numerical statement allows every real gain exponent. -/
theorem original_two_top_O_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (ellHi : ℕ) (tau : ℝ) (htau : 0 ≤ tau)
    (hsmall :
      let T : ℝ := max 1 (ellHi : ℝ) * tau
      let kappa : ℝ := 2 * max 1 T
      let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := sigma.toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau) +
          4 * tau * (16 : ℝ) ^ (d - 1) + tau * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktransverse : ℝ := 4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 (Kbox + Ktransverse + KshortBox))))
    (upsilon Cstar : ℝ) (z₁ z₇ : PhasePoint d)
    (firstSpeed : ‖z₁.2‖ ≤ |Real.log epsilon| ^ Cstar)
    (lastSpeed : ‖z₇.2‖ ≤ |Real.log epsilon| ^ Cstar) :
    let L := |Real.log epsilon|
    let R := L ^ Cstar
    let T : ℝ := max 1 (ellHi : ℝ) * tau
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma * V
    let N : ℝ := 1 + L / Real.log 2
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c * sigma *
      (2 * ENNReal.ofReal kappa * V +
        4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C + C * ENNReal.ofReal tau)
    let Khalf : ℝ≥0∞ := c * sigma *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) * ENNReal.ofReal tau
    let Ksmall : ℝ≥0∞ := c * sigma * ENNReal.ofReal (2 * R) *
      ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal tau
    let Kshort : ℝ≥0∞ := c * W
    (g * (Khigh + Khalf + Ksmall + Kshort)).toReal ≤
      epsilon ^ upsilon * L ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma * V
  let N : ℝ := 1 + L / Real.log 2
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let Khigh : ℝ≥0∞ := c * sigma *
    (2 * ENNReal.ofReal kappa * V +
      4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C + C * ENNReal.ofReal tau)
  let Khalf : ℝ≥0∞ := c * sigma *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) * ENNReal.ofReal tau
  let Ksmall : ℝ≥0∞ := c * sigma * ENNReal.ofReal (2 * R) *
    ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal tau
  let Kshort : ℝ≥0∞ := c * W
  let oldHigh : ℝ≥0∞ := c *
    (2 * ENNReal.ofReal kappa * V +
      4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C + C * ENNReal.ofReal tau) * sigma
  let oldHalf : ℝ≥0∞ := c *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) * ENNReal.ofReal tau * sigma
  let oldSmall : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  let shortOld : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
  let q : ℝ := 1 + 1 / Real.log 2
  let Kbox : ℝ := sigma.toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau) +
      4 * tau * (16 : ℝ) ^ (d - 1) + tau * (3 + T) * (2 * (3 + T)) ^ d)
  let Ktransverse : ℝ := 4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let KshortBox : ℝ := sigma.toReal * (2 : ℝ) ^ (d + 1)
  let Ktotal : ℝ := Kbox + Ktransverse + KshortBox
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  change (g * (Khigh + Khalf + Ksmall + Kshort)).toReal ≤
    epsilon ^ upsilon * L ^ (p + 2)
  have log_le : Real.log epsilon ≤ -(max 1 Ktotal) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Ktotal).trans
      ((by linarith : max 1 Ktotal ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cstar
  have htwoR : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have hT : 0 ≤ T := mul_nonneg
    (zero_le_one.trans (le_max_left 1 (ellHi : ℝ))) htau
  have hthree : 0 ≤ 3 + T := add_nonneg (by norm_num) hT
  have htwothree : 0 ≤ 2 * (3 + T) := mul_nonneg (by norm_num) hthree
  have hfirstR : 0 ≤ ‖z₁.2‖ + R := add_nonneg (norm_nonneg _) hR
  have c_le : c.toReal ≤ 2 * R := by
    simp only [c, ENNReal.ofReal_one, mul_one, ENNReal.toReal_ofReal hfirstR]
    change ‖z₁.2‖ ≤ R at firstSpeed
    linarith
  have high_eq : oldHigh = Khigh := by
    dsimp only [oldHigh, Khigh]
    ac_rfl
  have half_eq : oldHalf = Khalf := by
    dsimp only [oldHalf, Khalf]
    ac_rfl
  have oldSmall_nonneg : 0 ≤ oldSmall := by
    dsimp only [oldSmall]
    positivity
  have incoming :=
    OriginalAlternativeLogCoefficient.original_alternative_coefficient_toReal_le_log
      hd2 he hLogOne ellHi tau Cstar htau z₁ z₇ firstSpeed lastSpeed
  change oldHigh.toReal + oldHalf.toReal + oldSmall ≤ Kbox * L ^ (p + 1) at incoming
  rw [high_eq, half_eq] at incoming
  have high_half : Khigh.toReal + Khalf.toReal ≤ Kbox * L ^ (p + 1) := by
    linarith
  have radius_square : R ^ 2 ≤ L ^ (p + 1) := by
    have dimension : (2 : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast (show 2 ≤ d + 1 by omega)
    have exponent : Cstar * 2 ≤ p + 1 := by
      calc
        _ ≤ max 0 Cstar * 2 :=
          mul_le_mul_of_nonneg_right (le_max_right 0 Cstar) (by norm_num)
        _ ≤ max 0 Cstar * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left dimension (le_max_left 0 Cstar)
        _ = p := by dsimp only [p]; ring
        _ ≤ p + 1 := by linarith
    have identity : R ^ 2 = L ^ (Cstar * 2) :=
      (Real.rpow_mul_natCast hL.le Cstar 2).symm
    rw [identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent
  have small_bound : Ksmall.toReal ≤ Ktransverse * L ^ (p + 1) := by
    calc
      _ = c.toReal *
          (sigma.toReal * (2 * R) * (2 * (3 + T)) ^ (d - 1) * tau) := by
        simp only [Ksmall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal htwoR, ENNReal.toReal_ofReal htwothree,
          ENNReal.toReal_ofReal htau]
        ring
      _ ≤ (2 * R) *
          (sigma.toReal * (2 * R) * (2 * (3 + T)) ^ (d - 1) * tau) :=
        mul_le_mul_of_nonneg_right c_le (by positivity)
      _ = Ktransverse * R ^ 2 := by dsimp only [Ktransverse]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left radius_square (by dsimp only [Ktransverse]; positivity)
  have short_le : Kshort.toReal ≤ shortOld := by
    calc
      _ = c.toReal * (sigma.toReal * V.toReal) := by
        simp only [Kshort, W, ENNReal.toReal_mul]
      _ ≤ (2 * R) * (sigma.toReal * V.toReal) :=
        mul_le_mul_of_nonneg_right c_le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = shortOld := by dsimp only [shortOld]; ring
  have short_box :=
    OriginalShortTimeLogCoefficient.original_short_time_coefficient_le_log
      d epsilon Cstar hLogOne
  change shortOld ≤ KshortBox * L ^ (p + 1) at short_box
  have comparison : (Khigh + Khalf + Ksmall + Kshort).toReal ≤ Ktotal * L ^ (p + 1) := by
    calc
      _ ≤ Khigh.toReal + Khalf.toReal + Ksmall.toReal + Kshort.toReal :=
        ENNReal.toReal_add_le.trans (add_le_add
          (ENNReal.toReal_add_le.trans (add_le_add ENNReal.toReal_add_le le_rfl)) le_rfl)
      _ ≤ Kbox * L ^ (p + 1) + Ktransverse * L ^ (p + 1) +
          KshortBox * L ^ (p + 1) :=
        add_le_add (add_le_add high_half small_bound) (short_le.trans short_box)
      _ = _ := by dsimp only [Ktotal]; ring
  have absorbed := Molecule.ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 1)
    he (Real.rpow_nonneg he.le upsilon) hsmall
  have exponent : p + 1 + 1 = p + 2 := by ring
  have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 1) ≤
      epsilon ^ upsilon * L ^ (p + 2) := by
    simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
  calc
    _ = epsilon ^ upsilon * (Khigh + Khalf + Ksmall + Kshort).toReal := by
      rw [ENNReal.toReal_mul, show g.toReal = epsilon ^ upsilon from
        ENNReal.toReal_ofReal (Real.rpow_nonneg he.le upsilon)]
    _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 1)) :=
      mul_le_mul_of_nonneg_left comparison (Real.rpow_nonneg he.le upsilon)
    _ = epsilon ^ upsilon * Ktotal * L ^ (p + 1) := (mul_assoc _ _ _).symm
    _ ≤ _ := absorption

end

end Boltzmann.HardSphere.OriginalTwoTopOUniformLogCoefficient
