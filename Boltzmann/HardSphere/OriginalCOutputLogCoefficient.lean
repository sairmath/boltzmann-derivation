module

public import Boltzmann.HardSphere.OriginalShortTimeLogCoefficient
public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient

/-!
# Numerical logarithmic bound for the exact original C-output coefficients

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, with the fixed-constant convention on printed page 14.

This bounds the EXACT B=1 high/half/serial/cross coefficients of the
outgoing C source. The high coefficient contains the angular logarithm
twice; both factors are retained, yielding the power p+2 before any
constant absorption. The distinct-layer corollary adds the existing short
coefficient once. No coefficient-one p+2 conclusion is asserted.

The explicit constants depend only on d, ellHi and tau, not epsilon,
upsilon, the two phases or the arbitrary real Cstar. Endpoint speed bounds
are numerical hypotheses here; an original-source consumer must derive
them from nonzero Q support. Native velocity volume and the unnormalized
collision sphere are unchanged. No new geometry, source law, L1, epsilon
normalization, physical Delta correspondence or P9.3 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.OriginalCOutputLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact four C-output coefficients have a uniform numerical
majorant with TWO extra logarithmic powers. The constant is independent
of the arbitrary real support exponent and supplied endpoint phases. -/
theorem original_C_output_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (_he : 0 < epsilon)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (ellHi : ℕ) (tau Cstar : ℝ) (htau : 0 ≤ tau)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (z₁ z₇ : PhasePoint d)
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
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal tau)
    let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal
      ((2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
        (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) * ENNReal.ofReal tau
    let Kserial : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal * V.toReal
    let Kcross : ℝ := (1 : ℝ) * (2 * R) * tau * sigma.toReal * (2 * R) *
      (2 * (3 + T)) ^ (d - 1)
    let q : ℝ := 1 + 1 / Real.log 2
    let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
    let K_C : ℝ :=
      (2 : ℝ) ^ (d + 1) *
        (D₀ * tau + 2 * kappa * sigma.toReal +
          32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
      D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
      (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
      4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
    Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
      K_C * L ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (ellHi : ℝ) * tau
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
    2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
    Y * ENNReal.ofReal tau)
  let half : ℝ := (2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
    (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal half) * ENNReal.ofReal tau
  let Kserial : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal * V.toReal
  let Kcross : ℝ := (1 : ℝ) * (2 * R) * tau * sigma.toReal * (2 * R) *
    (2 * (3 + T)) ^ (d - 1)
  let q : ℝ := 1 + 1 / Real.log 2
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  let G := L ^ p
  let highConstant : ℝ := (2 : ℝ) ^ (d + 1) *
    (D₀ * tau + 2 * kappa * sigma.toReal + 32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q)
  let halfConstant : ℝ := D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q)
  let serialConstant : ℝ := (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d
  let crossConstant : ℝ := 4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cstar
  have htwoR : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have hT : 0 ≤ T := mul_nonneg
    (zero_le_one.trans (le_max_left 1 (ellHi : ℝ))) htau
  have hkappa : 0 ≤ kappa := mul_nonneg (by norm_num)
    (zero_le_one.trans (le_max_left 1 T))
  have hD : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 ≤ N := add_nonneg zero_le_one (div_nonneg hL.le hlogTwo.le)
  have hq : 0 ≤ q := add_nonneg zero_le_one (div_nonneg zero_le_one hlogTwo.le)
  have hsumR : 0 ≤ R + ‖z₇.2‖ := add_nonneg hR (norm_nonneg _)
  have hfirstR : 0 ≤ ‖z₁.2‖ + R := add_nonneg (norm_nonneg _) hR
  have hthree : 0 ≤ 3 + T := add_nonneg (by norm_num) hT
  have radiusPower (k : ℕ) (hk : k ≤ d + 1) : R ^ k ≤ G := by
    have exponent : Cstar * (k : ℝ) ≤ p := by
      calc
        _ ≤ max 0 Cstar * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right 0 Cstar) (Nat.cast_nonneg k)
        _ ≤ max 0 Cstar * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (le_max_left 0 Cstar)
        _ = p := by dsimp only [p]; ring
    have identity : R ^ k = L ^ (Cstar * (k : ℝ)) :=
      (Real.rpow_mul_natCast hL.le Cstar k).symm
    rw [identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent
  have hG : 0 ≤ G := Real.rpow_nonneg hL.le p
  have squareOne : 1 ≤ L ^ 2 := one_le_pow₀ hLogOne
  have leSquare : L ≤ L ^ 2 := by nlinarith [hLogOne]
  have grow : G ≤ G * L ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left squareOne hG
  have N_le : N ≤ q * L := by
    calc
      _ ≤ L + L / Real.log 2 := add_le_add hLogOne le_rfl
      _ = _ := by dsimp only [q]; ring
  have N_square : N ^ 2 ≤ q ^ 2 * L ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hN N_le 2
  have N_le_square : N ≤ q * L ^ 2 :=
    N_le.trans (mul_le_mul_of_nonneg_left leSquare hq)
  have D_real : D.toReal = D₀ := by
    simp only [D, D₀, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, ENNReal.toReal_pow]
  have c_le : c.toReal ≤ 2 * R := by
    simp only [c, ENNReal.ofReal_one, mul_one, ENNReal.toReal_ofReal hfirstR]
    change ‖z₁.2‖ ≤ R at firstSpeed
    linarith
  have V_le : V.toReal ≤ (2 * R) ^ d := by
    have volumeBound := ENNReal.toReal_mono
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d R hR)
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal htwoR] using volumeBound
  have W_le : W.toReal ≤ sigma.toReal * (2 * R) ^ d := by
    simpa only [W, ENNReal.toReal_mul] using
      mul_le_mul_of_nonneg_left V_le ENNReal.toReal_nonneg
  have X_le : X.toReal ≤ D₀ * (2 * R) ^ d := by
    simpa only [X, ENNReal.toReal_mul, D_real] using
      mul_le_mul_of_nonneg_left V_le hD
  have contactPower : (R + ‖z₇.2‖) * (2 * R) ^ (d - 1) ≤ (2 * R) ^ d := by
    have upper : R + ‖z₇.2‖ ≤ 2 * R := by
      change ‖z₇.2‖ ≤ R at lastSpeed
      linarith
    calc
      _ ≤ (2 * R) * (2 * R) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right upper (pow_nonneg htwoR _)
      _ = _ := by
        rw [← pow_succ']
        congr 1
        omega
  have Y_le : Y.toReal ≤ 8 * D₀ * N * (2 * R) ^ d := by
    calc
      _ = 8 * D₀ * N * ((R + ‖z₇.2‖) * (2 * R) ^ (d - 1)) := by
        simp only [Y, ENNReal.toReal_mul, D_real, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal hN, ENNReal.toReal_ofReal hsumR,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal htwoR]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left contactPower (by positivity)
  have core_le :
      (X * ENNReal.ofReal tau + 2 * ENNReal.ofReal kappa * W +
        4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y + Y * ENNReal.ofReal tau).toReal ≤
      D₀ * (2 * R) ^ d * tau + 2 * kappa * (sigma.toReal * (2 * R) ^ d) +
        4 * N * kappa * (8 * D₀ * N * (2 * R) ^ d) +
        (8 * D₀ * N * (2 * R) ^ d) * tau := by
    calc
      _ ≤ (X * ENNReal.ofReal tau).toReal + (2 * ENNReal.ofReal kappa * W).toReal +
          (4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y).toReal +
          (Y * ENNReal.ofReal tau).toReal :=
        ENNReal.toReal_add_le.trans (add_le_add
          (ENNReal.toReal_add_le.trans (add_le_add ENNReal.toReal_add_le le_rfl)) le_rfl)
      _ = X.toReal * tau + 2 * kappa * W.toReal +
          4 * N * kappa * Y.toReal + Y.toReal * tau := by
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal htau, ENNReal.toReal_ofReal hkappa, ENNReal.toReal_ofReal hN]
      _ ≤ _ := add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right X_le htau)
          (mul_le_mul_of_nonneg_left W_le (by positivity)))
        (mul_le_mul_of_nonneg_left Y_le (by positivity)))
        (mul_le_mul_of_nonneg_right Y_le htau)
  have high_box : Khigh.toReal ≤ (2 * R) ^ (d + 1) *
      (D₀ * tau + 2 * kappa * sigma.toReal + 32 * D₀ * kappa * N ^ 2 + 8 * D₀ * tau * N) := by
    calc
      _ = c.toReal *
          (X * ENNReal.ofReal tau + 2 * ENNReal.ofReal kappa * W +
            4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y + Y * ENNReal.ofReal tau).toReal :=
        ENNReal.toReal_mul
      _ ≤ (2 * R) *
          (D₀ * (2 * R) ^ d * tau + 2 * kappa * (sigma.toReal * (2 * R) ^ d) +
            4 * N * kappa * (8 * D₀ * N * (2 * R) ^ d) +
            (8 * D₀ * N * (2 * R) ^ d) * tau) :=
        mul_le_mul c_le core_le ENNReal.toReal_nonneg htwoR
      _ = _ := by rw [pow_succ]; ring
  have high_bracket :
      D₀ * tau + 2 * kappa * sigma.toReal + 32 * D₀ * kappa * N ^ 2 + 8 * D₀ * tau * N ≤
        (D₀ * tau + 2 * kappa * sigma.toReal +
          32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) * L ^ 2 := by
    have near : D₀ * tau ≤ D₀ * tau * L ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left squareOne (mul_nonneg hD htau)
    have sphere : 2 * kappa * sigma.toReal ≤ 2 * kappa * sigma.toReal * L ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left squareOne
        (show 0 ≤ 2 * kappa * sigma.toReal by positivity)
    have shell := mul_le_mul_of_nonneg_left N_square
      (show 0 ≤ 32 * D₀ * kappa by positivity)
    have tail := mul_le_mul_of_nonneg_left N_le_square
      (show 0 ≤ 8 * D₀ * tau by positivity)
    calc
      _ ≤ D₀ * tau * L ^ 2 + 2 * kappa * sigma.toReal * L ^ 2 +
          32 * D₀ * kappa * (q ^ 2 * L ^ 2) + 8 * D₀ * tau * (q * L ^ 2) :=
        add_le_add (add_le_add (add_le_add near sphere) shell) tail
      _ = _ := by ring
  have high_log : Khigh.toReal ≤ highConstant * (G * L ^ 2) := by
    calc
      _ ≤ (2 * R) ^ (d + 1) *
          ((D₀ * tau + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) * L ^ 2) :=
        high_box.trans (mul_le_mul_of_nonneg_left high_bracket (pow_nonneg htwoR _))
      _ = (2 : ℝ) ^ (d + 1) * R ^ (d + 1) *
          ((D₀ * tau + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) * L ^ 2) := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ (d + 1) * G *
          ((D₀ * tau + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) * L ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (radiusPower (d + 1) le_rfl) (by positivity)) (by positivity)
      _ = _ := by dsimp only [highConstant]; ring
  have hU : 0 ≤ 1 + upsilon * L / Real.log 2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hupsilon.1.le hL.le) hlogTwo.le)
  have U_le : 1 + upsilon * L / Real.log 2 ≤ N := by
    have upsilonOne : upsilon ≤ 1 := hupsilon.2.le.trans (by norm_num)
    have product : upsilon * L ≤ L := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right upsilonOne hL.le
    exact add_le_add le_rfl (div_le_div_of_nonneg_right product hlogTwo.le)
  have half_le : half ≤ (2 * R) ^ d * (1 + 16 * N) := by
    calc
      _ = (2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
          ((R + ‖z₇.2‖) * (2 * R) ^ (d - 1)) := by dsimp only [half]; ring
      _ ≤ (2 * R) ^ d + 16 * N * (2 * R) ^ d := by
        apply add_le_add le_rfl
        exact mul_le_mul (mul_le_mul_of_nonneg_left U_le (by norm_num)) contactPower
          (mul_nonneg hsumR (pow_nonneg htwoR _)) (by positivity)
      _ = _ := by ring
  have hhalf : 0 ≤ half := by dsimp only [half]; positivity
  have half_box : Khalf.toReal ≤ D₀ * tau * (2 * R) ^ (d + 1) * (1 + 16 * N) := by
    calc
      _ = c.toReal * (D₀ * half) * tau := by
        simp only [Khalf, ENNReal.toReal_mul, D_real,
          ENNReal.toReal_ofReal hhalf, ENNReal.toReal_ofReal htau]
      _ ≤ (2 * R) * (D₀ * ((2 * R) ^ d * (1 + 16 * N))) * tau :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul c_le (mul_le_mul_of_nonneg_left half_le hD)
            (mul_nonneg hD hhalf) htwoR) htau
      _ = _ := by rw [pow_succ]; ring
  have half_bracket : 1 + 16 * N ≤ (1 + 16 * q) * L ^ 2 := by
    have scaled := mul_le_mul_of_nonneg_left N_le_square (by norm_num : (0 : ℝ) ≤ 16)
    calc
      _ ≤ L ^ 2 + 16 * (q * L ^ 2) := add_le_add squareOne scaled
      _ = _ := by ring
  have half_log : Khalf.toReal ≤ halfConstant * (G * L ^ 2) := by
    calc
      _ ≤ D₀ * tau * (2 * R) ^ (d + 1) * ((1 + 16 * q) * L ^ 2) :=
        half_box.trans (mul_le_mul_of_nonneg_left half_bracket (by positivity))
      _ = D₀ * tau * (2 : ℝ) ^ (d + 1) * R ^ (d + 1) *
          ((1 + 16 * q) * L ^ 2) := by rw [mul_pow]; ring
      _ ≤ D₀ * tau * (2 : ℝ) ^ (d + 1) * G * ((1 + 16 * q) * L ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (radiusPower (d + 1) le_rfl) (by positivity)) (by positivity)
      _ = _ := by dsimp only [halfConstant]; ring
  have serial_log : Kserial ≤ serialConstant * (G * L ^ 2) := by
    calc
      _ ≤ (1 : ℝ) * (3 + T) * tau * sigma.toReal * (2 * R) ^ d :=
        mul_le_mul_of_nonneg_left V_le (by positivity)
      _ = serialConstant * R ^ d := by dsimp only [serialConstant]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((radiusPower d (by omega)).trans grow) (by
        dsimp only [serialConstant]; positivity)
  have cross_log : Kcross ≤ crossConstant * (G * L ^ 2) := by
    calc
      _ = crossConstant * R ^ 2 := by dsimp only [Kcross, crossConstant]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((radiusPower 2 (by omega)).trans grow) (by
        dsimp only [crossConstant]; positivity)
  have combined := add_le_add (add_le_add (add_le_add high_log half_log) serial_log) cross_log
  have power_product : G * L ^ 2 = L ^ (p + 2) := by
    rw [Real.rpow_add hL, Real.rpow_two]
  calc
    Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
        highConstant * (G * L ^ 2) + halfConstant * (G * L ^ 2) +
          serialConstant * (G * L ^ 2) + crossConstant * (G * L ^ 2) := combined
    _ = _ := by
      rw [power_product]
      dsimp only [highConstant, halfConstant, serialConstant, crossConstant]
      ring

/-- Adding the exact distinct-layer short-window coefficient ONCE changes
only the explicit constant. No source estimate or coefficient absorption
is repeated here. -/
theorem original_C_output_distinct_layer_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (ellHi : ℕ) (tau Cstar : ℝ) (htau : 0 ≤ tau)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (z₁ z₇ : PhasePoint d)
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
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal tau)
    let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal
      ((2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
        (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) * ENNReal.ofReal tau
    let Kserial : ℝ := (1 : ℝ) * (3 + T) * tau * sigma.toReal * V.toReal
    let Kcross : ℝ := (1 : ℝ) * (2 * R) * tau * sigma.toReal * (2 * R) *
      (2 * (3 + T)) ^ (d - 1)
    let Kshort : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
    let q : ℝ := 1 + 1 / Real.log 2
    let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
    let K_C : ℝ :=
      (2 : ℝ) ^ (d + 1) *
        (D₀ * tau + 2 * kappa * sigma.toReal +
          32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
      D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
      (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
      4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
    Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
      (K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)) *
        L ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  have base := original_C_output_coefficient_toReal_le_log hd2 he hLogOne
    ellHi tau Cstar htau upsilon hupsilon z₁ z₇ firstSpeed lastSpeed
  have short := OriginalShortTimeLogCoefficient.original_short_time_coefficient_le_log
    d epsilon Cstar hLogOne
  have power_le :
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 1) ≤
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) :=
    Real.rpow_le_rpow_of_exponent_le hLogOne (by linarith)
  have shortRaised := short.trans (mul_le_mul_of_nonneg_left power_le
    (show 0 ≤ (collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1) by
      positivity))
  convert add_le_add shortRaised base using 1 <;> (first | rfl | ring)

end

end Boltzmann.HardSphere.OriginalCOutputLogCoefficient
