module

public import Boltzmann.HardSphere.AffineTubeLogCoefficient
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic majorant of the exact incoming original-alternative coefficient

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, with the fixed-constant convention on printed page 14.

This is a purely numerical estimate for the EXACT three coefficients of
the actual incoming original-alternative source theorem, with B=1 and
R=abs(log epsilon)^Cstar. Both supplied fixed velocities are bounded by R
explicitly here; a source consumer must derive those bounds from the SAME
original test support in its nonzero branch. They are not automatic bounds
on arbitrary boundary parameters.

The existing native velocity-ball box bound is used without normalizing
the collision sphere. The displayed Kbox is independent of epsilon, the
two phases, Cstar and Q; its parameters d, ellHi and tau are held fixed.
Arbitrary real Cstar is retained through max 0 Cstar. The proof does not
absorb Kbox, change an epsilon exponent, or assert a source identity,
mixed-fixed disintegration, weak-contact formula or Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.OriginalAlternativeLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem ball_toReal_le_box (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : Velocity d) R)).toReal ≤ (2 * R) ^ d := by
  have bound := ENNReal.toReal_mono
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d R hR)
  simpa only [ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)] using bound

/-- The exact B=1 high/half/small coefficient sum is at most a fixed
explicit Kbox times one additional logarithmic power. The positive-epsilon
premise retains the source regime; the numerical argument itself only
uses the displayed logarithmic lower bound. -/
theorem original_alternative_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (_he : 0 < epsilon)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (ellHi : ℕ) (tau Cstar : ℝ) (htau : 0 ≤ tau)
    (z₁ z₇ : PhasePoint d)
    (firstSpeed : ‖z₁.2‖ ≤ |Real.log epsilon| ^ Cstar)
    (lastSpeed : ‖z₇.2‖ ≤ |Real.log epsilon| ^ Cstar) :
    let L := |Real.log epsilon|
    let R := L ^ Cstar
    let T : ℝ := max 1 (ellHi : ℝ) * tau
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let N : ℝ := 1 + L / Real.log 2
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
    let Khigh : ℝ≥0∞ := c *
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal tau) * sigma
    let Khalf : ℝ≥0∞ := c *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
      ENNReal.ofReal tau * sigma
    let Ksmall : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal *
      (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
    let q : ℝ := 1 + 1 / Real.log 2
    let Kbox : ℝ := sigma.toReal *
      ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau) +
        4 * tau * (16 : ℝ) ^ (d - 1) + tau * (3 + T) * (2 * (3 + T)) ^ d)
    Khigh.toReal + Khalf.toReal + Ksmall ≤
      Kbox * L ^ (((d : ℝ) + 1) * max 0 Cstar + 1) := by
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let Khigh : ℝ≥0∞ := c *
    (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
      C * ENNReal.ofReal tau) * sigma
  let Khalf : ℝ≥0∞ := c *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
    ENNReal.ofReal tau * sigma
  let Ksmall : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  let q : ℝ := 1 + 1 / Real.log 2
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  let G := L ^ p
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cstar
  have hT : 0 ≤ T := mul_nonneg
    (zero_le_one.trans (le_max_left 1 (ellHi : ℝ))) htau
  have hkappa : 0 ≤ kappa := mul_nonneg (by norm_num)
    (zero_le_one.trans (le_max_left 1 T))
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 ≤ N := add_nonneg zero_le_one (div_nonneg hL.le hlogTwo.le)
  have hq : 0 ≤ q := add_nonneg zero_le_one (div_nonneg zero_le_one hlogTwo.le)
  have htwoR : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have hsumR : 0 ≤ R + ‖z₇.2‖ := add_nonneg hR (norm_nonneg _)
  have hfirstR : 0 ≤ ‖z₁.2‖ + R := add_nonneg (norm_nonneg _) hR
  have hthree : 0 ≤ 3 + T := add_nonneg (by norm_num) hT
  have radius_power : R ^ (d + 1) ≤ G := by
    have exponent : Cstar * ((d : ℝ) + 1) ≤ p := by
      calc
        _ ≤ max 0 Cstar * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right 0 Cstar) (by positivity)
        _ = p := by dsimp only [p]; ring
    have identity : R ^ (d + 1) = L ^ (Cstar * ((d : ℝ) + 1)) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using
        (Real.rpow_mul_natCast hL.le Cstar (d + 1)).symm
    rw [identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent
  have hGOne : 1 ≤ G := Real.one_le_rpow hLogOne
    (mul_nonneg (by positivity) (le_max_left 0 Cstar))
  have hG : 0 ≤ G := zero_le_one.trans hGOne
  have grow : G ≤ G * L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLogOne hG
  have growOne : 1 ≤ G * L := hGOne.trans grow
  have N_le : N ≤ q * L := by
    calc
      N ≤ L + L / Real.log 2 := add_le_add hLogOne le_rfl
      _ = q * L := by dsimp only [q]; ring
  have c_le : c.toReal ≤ 2 * R := by
    simp only [c, ENNReal.toReal_ofReal hfirstR, ENNReal.ofReal_one, mul_one]
    change ‖z₁.2‖ ≤ R at firstSpeed
    linarith
  have C_le : C.toReal ≤ 4 * (2 * R) ^ d := by
    have upper : R + ‖z₇.2‖ ≤ 2 * R := by
      change ‖z₇.2‖ ≤ R at lastSpeed
      linarith
    calc
      C.toReal = 4 * (R + ‖z₇.2‖) * (2 * R) ^ (d - 1) := by
        simp only [C, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hsumR,
          ENNReal.toReal_ofReal htwoR]
      _ ≤ 4 * (2 * R) * (2 * R) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left upper (by norm_num)) (pow_nonneg htwoR _)
      _ = 4 * (2 * R) ^ d := by
        rw [mul_assoc, ← pow_succ']
        exact congrArg (fun n : ℕ => 4 * (2 * R) ^ n)
          (by omega : (d - 1) + 1 = d)
  have V_le : V.toReal ≤ (2 * R) ^ d := ball_toReal_le_box d R hR
  have core_le :
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal tau).toReal ≤
      2 * kappa * (2 * R) ^ d + 4 * N * kappa * (4 * (2 * R) ^ d) +
        (4 * (2 * R) ^ d) * tau := by
    calc
      _ ≤ (2 * ENNReal.ofReal kappa * V).toReal +
          (4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C).toReal +
          (C * ENNReal.ofReal tau).toReal :=
        ENNReal.toReal_add_le.trans (add_le_add ENNReal.toReal_add_le le_rfl)
      _ = 2 * kappa * V.toReal + 4 * N * kappa * C.toReal + C.toReal * tau := by
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal hkappa, ENNReal.toReal_ofReal hN,
          ENNReal.toReal_ofReal htau]
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left V_le (by positivity))
          (mul_le_mul_of_nonneg_left C_le (by positivity)))
        (mul_le_mul_of_nonneg_right C_le htau)
  have high_box : Khigh.toReal ≤
      sigma.toReal * (2 * R) ^ (d + 1) * (2 * kappa + 16 * N * kappa + 4 * tau) := by
    calc
      _ = c.toReal *
          (2 * ENNReal.ofReal kappa * V +
            4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
            C * ENNReal.ofReal tau).toReal * sigma.toReal := by
        simp only [Khigh, ENNReal.toReal_mul]
      _ ≤ (2 * R) *
          (2 * kappa * (2 * R) ^ d + 4 * N * kappa * (4 * (2 * R) ^ d) +
            (4 * (2 * R) ^ d) * tau) * sigma.toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul c_le core_le ENNReal.toReal_nonneg htwoR) ENNReal.toReal_nonneg
      _ = _ := by rw [pow_succ]; ring
  have bracket : 2 * kappa + 16 * N * kappa + 4 * tau ≤
      (2 * kappa + 16 * kappa * q + 4 * tau) * L := by
    have near := mul_le_mul_of_nonneg_left hLogOne
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkappa)
    have shell := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left N_le (by norm_num : (0 : ℝ) ≤ 16)) hkappa
    have tail := mul_le_mul_of_nonneg_left hLogOne
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) htau)
    nlinarith
  have high_log : Khigh.toReal ≤ sigma.toReal *
      ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau)) * (G * L) := by
    calc
      _ ≤ sigma.toReal * (2 * R) ^ (d + 1) *
          ((2 * kappa + 16 * kappa * q + 4 * tau) * L) :=
        high_box.trans (mul_le_mul_of_nonneg_left bracket (by positivity))
      _ = sigma.toReal * (2 : ℝ) ^ (d + 1) *
          R ^ (d + 1) * ((2 * kappa + 16 * kappa * q + 4 * tau) * L) := by
        rw [mul_pow]
        ring
      _ ≤ sigma.toReal * (2 : ℝ) ^ (d + 1) *
          G * ((2 * kappa + 16 * kappa * q + 4 * tau) * L) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left radius_power (by positivity)) (by positivity)
      _ = _ := by ring
  have half_power : (8 * (R + ‖z₇.2‖)) ^ (d - 1) ≤ (16 * R) ^ (d - 1) := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hsumR)
    change ‖z₇.2‖ ≤ R at lastSpeed
    linarith
  have half_box : Khalf.toReal ≤
      sigma.toReal * (4 * tau * (16 : ℝ) ^ (d - 1)) * R ^ (d + 1) := by
    have hhalf : 0 ≤ (2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1) := by positivity
    calc
      _ = c.toReal * ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) * tau *
          sigma.toReal := by
        simp only [Khalf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hhalf,
          ENNReal.toReal_ofReal htau]
      _ ≤ (2 * R) * ((2 * R) * (16 * R) ^ (d - 1)) * tau * sigma.toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul c_le (mul_le_mul_of_nonneg_left half_power htwoR)
              hhalf htwoR) htau) ENNReal.toReal_nonneg
      _ = _ := by
        rw [mul_pow]
        have powers : R ^ 2 * R ^ (d - 1) = R ^ (d + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          _ = sigma.toReal * (4 * tau * (16 : ℝ) ^ (d - 1)) *
              (R ^ 2 * R ^ (d - 1)) := by ring
          _ = _ := by rw [powers]
  have half_log : Khalf.toReal ≤
      sigma.toReal * (4 * tau * (16 : ℝ) ^ (d - 1)) * (G * L) :=
    half_box.trans (mul_le_mul_of_nonneg_left (radius_power.trans grow) (by positivity))
  have small_log : Ksmall ≤
      sigma.toReal * (tau * (3 + T) * (2 * (3 + T)) ^ d) * (G * L) := by
    have ball := ball_toReal_le_box d (3 + T) hthree
    calc
      _ ≤ sigma.toReal * (tau * (3 + T) * (2 * (3 + T)) ^ d) := by
        dsimp only [Ksmall]
        calc
          _ ≤ (1 : ℝ) * (3 + T) * tau * sigma.toReal * (2 * (3 + T)) ^ d :=
            mul_le_mul_of_nonneg_left ball (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left growOne
          (show 0 ≤ sigma.toReal * (tau * (3 + T) * (2 * (3 + T)) ^ d) by positivity)
  have combined := add_le_add (add_le_add high_log half_log) small_log
  have power_product : G * L = L ^ (p + 1) :=
    (Real.rpow_add_one hL.ne' p).symm
  calc
    Khigh.toReal + Khalf.toReal + Ksmall ≤
        sigma.toReal * ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * tau)) *
            (G * L) +
          sigma.toReal * (4 * tau * (16 : ℝ) ^ (d - 1)) * (G * L) +
          sigma.toReal * (tau * (3 + T) * (2 * (3 + T)) ^ d) * (G * L) := combined
    _ = _ := by rw [power_product]; ring

end

end Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
