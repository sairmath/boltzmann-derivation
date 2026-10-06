module

public import Boltzmann.HardSphere.OriginalCOutputLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Exact serial two-top coefficient to uniform logarithmic bound



Locked arXiv:2408.07818v3, P9.3(1), complete printed78--79 and the
fixed-constant convention on printed14. This is a numerical B=1 comparison
for the literal serial high/half/normal-flux-small/short coefficient sum.
The small coefficient is exactly (3+T)*sphereMass*ballVolume*tau, with
no transverse-cylinder or fixed-speed factor. It equals the existing
numerical serial coefficient; the nonnegative cross term is padding only.
No geometric/source orientations are identified by this comparison.

The same explicit d/ellHi/tau-only threshold precedes upsilon, arbitrary
real Cstar and endpoint phases. Both angular logarithms remain and one
scalar absorption yields coefficient one at ((d+1)*max(0,Cstar)+3).
No source/L1/physicalDelta/ambient-essential or fullP9.3 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.OriginalTwoTopSerialUniformLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact native two-top B=1 coefficient sum has a coefficient-one
logarithmic bound at a threshold fixed before the support exponent and
endpoint phases. The paper's strict upsilon range is retained. -/
theorem original_two_top_serial_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (ellHi : ℕ) (tau : ℝ) (htau : 0 ≤ tau)
    (hsmall :
      let T : ℝ := max 1 (ellHi : ℝ) * tau
      let kappa : ℝ := 2 * max 1 T
      let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
      let q : ℝ := 1 + 1 / Real.log 2
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * tau + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
        D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
        4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      epsilon ≤ Real.exp (-(max 1 (K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ) (z₁ z₇ : PhasePoint d)
    (firstSpeed : ‖z₁.2‖ ≤ |Real.log epsilon| ^ Cstar)
    (lastSpeed : ‖z₇.2‖ ≤ |Real.log epsilon| ^ Cstar) :
    let L := |Real.log epsilon|
    let R := L ^ Cstar
    let T : ℝ := max 1 (ellHi : ℝ) * tau
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let N : ℝ := 1 + L / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal tau)
    let half : ℝ := (2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
      (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)
    let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal tau
    let Ksmall : ℝ≥0∞ := ENNReal.ofReal (3 + T) * ENNReal.ofReal (1 : ℝ) * W * ENNReal.ofReal tau
    let Kshort : ℝ≥0∞ := c * W
    (g * (Khigh + Khalf + Ksmall + Kshort)).toReal ≤
      epsilon ^ upsilon * L ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
    2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
    Y * ENNReal.ofReal tau)
  let half : ℝ := (2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
    (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal tau
  let Ksmall : ℝ≥0∞ := ENNReal.ofReal (3 + T) * ENNReal.ofReal (1 : ℝ) * W * ENNReal.ofReal tau
  let Kshort : ℝ≥0∞ := c * W
  let oldHalf : ℝ≥0∞ := c * (D * ENNReal.ofReal half) * ENNReal.ofReal tau
  let Kserial : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal * V.toReal
  let Kcross : ℝ := (1 : ℝ) * (2 * R) * tau * sigma.toReal * (2 * R) *
    (2 * (3 + T)) ^ (d - 1)
  let shortOld : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
  let q : ℝ := 1 + 1 / Real.log 2
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let K_C : ℝ :=
    (2 : ℝ) ^ (d + 1) *
      (D₀ * tau + 2 * kappa * sigma.toReal +
        32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
    D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
    (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
    4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  change (g * (Khigh + Khalf + Ksmall + Kshort)).toReal ≤
    epsilon ^ upsilon * L ^ (p + 3)
  have log_le : Real.log epsilon ≤ -(max 1 Ktotal) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Ktotal).trans
      ((by linarith : max 1 Ktotal ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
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
  have small_eq : Ksmall.toReal = Kserial := by
    simp only [Ksmall, W, Kserial, ENNReal.ofReal_one, mul_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hthree,
      ENNReal.toReal_ofReal htau]
    ring
  have short_le : Kshort.toReal ≤ shortOld := by
    calc
      _ = c.toReal * (sigma.toReal * V.toReal) := by
        simp only [Kshort, W, ENNReal.toReal_mul]
      _ ≤ (2 * R) * (sigma.toReal * V.toReal) :=
        mul_le_mul_of_nonneg_right c_le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = shortOld := by dsimp only [shortOld]; ring
  have half_eq : oldHalf = Khalf := by
    dsimp only [oldHalf, Khalf]
    ac_rfl
  have cross_nonneg : 0 ≤ Kcross := by
    dsimp only [Kcross]
    positivity
  have comparison :
      (Khigh + Khalf + Ksmall + Kshort).toReal ≤
        shortOld + Khigh.toReal + oldHalf.toReal + Kserial + Kcross := by
    calc
      _ ≤ Khigh.toReal + Khalf.toReal + Ksmall.toReal + Kshort.toReal :=
        ENNReal.toReal_add_le.trans (add_le_add
          (ENNReal.toReal_add_le.trans (add_le_add ENNReal.toReal_add_le le_rfl)) le_rfl)
      _ ≤ Khigh.toReal + Khalf.toReal + Kserial + shortOld :=
        add_le_add (add_le_add le_rfl small_eq.le) short_le
      _ ≤ shortOld + Khigh.toReal + oldHalf.toReal + Kserial + Kcross := by
        rw [half_eq]
        linarith
  have coefficient :=
    OriginalCOutputLogCoefficient.original_C_output_distinct_layer_coefficient_toReal_le_log
      hd2 he hLogOne ellHi tau Cstar htau upsilon hupsilon z₁ z₇ firstSpeed lastSpeed
  change shortOld + Khigh.toReal + oldHalf.toReal + Kserial + Kcross ≤
    Ktotal * L ^ (p + 2) at coefficient
  have absorbed := Molecule.ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 2)
    he (Real.rpow_nonneg he.le upsilon) hsmall
  have exponent : p + 2 + 1 = p + 3 := by ring
  have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 2) ≤
      epsilon ^ upsilon * L ^ (p + 3) := by
    simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
  calc
    _ = epsilon ^ upsilon * (Khigh + Khalf + Ksmall + Kshort).toReal := by
      rw [ENNReal.toReal_mul, show g.toReal = epsilon ^ upsilon from
        ENNReal.toReal_ofReal (Real.rpow_nonneg he.le upsilon)]
    _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 2)) :=
      mul_le_mul_of_nonneg_left (comparison.trans coefficient) (Real.rpow_nonneg he.le upsilon)
    _ = epsilon ^ upsilon * Ktotal * L ^ (p + 2) := (mul_assoc _ _ _).symm
    _ ≤ _ := absorption

end

end Boltzmann.HardSphere.OriginalTwoTopSerialUniformLogCoefficient
