module

public import Boltzmann.Estimates.BottomPositionLogCoefficient
public import Boltzmann.Estimates.NormalPositionLogCoefficient
public import Boltzmann.Estimates.PerpendicularPositionLogCoefficient

/-!
# Uniform logarithmic coefficient for the three position-pair slices

Locked arXiv:2408.07818v3, Proposition 9.2, printed pages 77--78,
with the fixed-constant convention on printed page 14.

The actual indexed position-pair bound uses the maximum of the full-ball,
normal-slab and perpendicular-cylinder slice coefficients, with the common
width h=abs(epsilon)+rho. Here rho=r=epsilon^(1-upsilon). The full and
perpendicular coefficients are exactly the already proved coefficients.
For the normal coefficient, h<=2r enlarges its shell and tail by at most
two; retaining the factor two on its near term gives a valid bound on the
entire coefficient. Finiteness is proved before using toReal monotonicity.

The maximum is handled by its actual attaining branch, not by summing
three source estimates. The resulting constant is exactly the maximum
of the full constant, twice the normal constant and the perpendicular
constant. Cv remains an arbitrary real number. This file proves only a
numeric coefficient inequality, with no source, test or L1 premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.UniformPositionPairLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem coefficient_width_le_double
    (V A N tau : ℝ≥0∞) (r h : ℝ) (hscale : h ≤ 2 * r) :
    V * ENNReal.ofReal (2 * r) + N * (A * ENNReal.ofReal (4 * h)) +
        A * ENNReal.ofReal h * tau ≤
      2 * (V * ENNReal.ofReal (2 * r) + N * (A * ENNReal.ofReal (4 * r)) +
        A * ENNReal.ofReal r * tau) := by
  have width : ENNReal.ofReal h ≤ 2 * ENNReal.ofReal r := by
    calc
      ENNReal.ofReal h ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal hscale
      _ = 2 * ENNReal.ofReal r := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have four_width : ENNReal.ofReal (4 * h) ≤ 2 * ENNReal.ofReal (4 * r) := by
    calc
      ENNReal.ofReal (4 * h) ≤ ENNReal.ofReal (2 * (4 * r)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * ENNReal.ofReal (4 * r) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have near : V * ENNReal.ofReal (2 * r) ≤ 2 * (V * ENNReal.ofReal (2 * r)) := by
    calc
      _ = 1 * (V * ENNReal.ofReal (2 * r)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_rfl
  calc
    _ ≤ 2 * (V * ENNReal.ofReal (2 * r)) +
        N * (A * (2 * ENNReal.ofReal (4 * r))) +
        A * (2 * ENNReal.ofReal r) * tau :=
      add_le_add
        (add_le_add near (mul_le_mul' le_rfl (mul_le_mul' le_rfl four_width)))
        (mul_le_mul' (mul_le_mul' le_rfl width) le_rfl)
    _ = _ := by ring

/-- The literal maximum slice coefficient has a uniform epsilon gain,
with twice the normal coefficient accounting for the common enlarged width.
All exponents remain real and the constant depends only on d and tau. -/
theorem uniform_position_pair_coefficient_toReal_le_log_gain
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (B tau Cv : ℝ) (hB : 0 ≤ B) (htau : 0 ≤ tau) :
    let L := |Real.log epsilon|
    let r := epsilon ^ (1 - upsilon)
    let h := |epsilon| + r
    let R := L ^ Cv
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let Afull : ℝ≥0∞ := euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
    let Anormal : ℝ≥0∞ := (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
    let Amax := max Afull (max Anormal Aperp)
    let A := C * HardSphere.collisionSphereMeasure d Set.univ * Amax
    let K := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * ENNReal.ofReal tau
    let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
    let c := (euclideanBallVolumeConstant d).toReal
    let kFull := sigma * c *
      (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * tau))
    let kNormal := sigma *
      (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + tau))
    let kPerp := sigma *
      (4 * c + (2 : ℝ) ^ (2 * d - 1) * (8 * (1 + 1 / Real.log 2) + 2 * tau))
    K.toReal ≤ epsilon ^ upsilon * B * max kFull (max (2 * kNormal) kPerp) *
      L ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  simp only [abs_of_pos he]
  have hd : 0 < d := by omega
  let L := |Real.log epsilon|
  let r := epsilon ^ (1 - upsilon)
  let h := epsilon + r
  let R := L ^ Cv
  let N := 1 + |Real.log r| / Real.log 2
  let E := epsilon ^ upsilon
  let G := L ^ (((d : ℝ) + 1) * max 0 Cv + 1)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let Afull : ℝ≥0∞ := euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
  let Anormal : ℝ≥0∞ := (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)
  let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
  let coefficient : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun alpha width =>
    V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal N * ((C * sigma * alpha) * ENNReal.ofReal (4 * width)) +
      (C * sigma * alpha) * ENNReal.ofReal width * ENNReal.ofReal tau
  let c := (euclideanBallVolumeConstant d).toReal
  let kFull := sigma.toReal * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * tau))
  let kNormal := sigma.toReal *
    (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + tau))
  let kPerp := sigma.toReal *
    (4 * c + (2 : ℝ) ^ (2 * d - 1) * (8 * (1 + 1 / Real.log 2) + 2 * tau))
  change (coefficient (max Afull (max Anormal Aperp)) h).toReal ≤
    E * B * max kFull (max (2 * kNormal) kPerp) * G
  have full_bound : (coefficient Afull h).toReal ≤ E * B * kFull * G :=
    BottomPositionLogCoefficient.bottom_position_coefficient_toReal_le_log_gain
      hd he heOne hLogOne upsilon hupsilon B tau Cv hB htau
  have normal_bound : (coefficient Anormal r).toReal ≤ E * B * kNormal * G :=
    NormalPositionLogCoefficient.normal_position_coefficient_toReal_le_log_gain
      hd he heOne hLogOne upsilon hupsilon B tau Cv hB htau
  have perp_bound : (coefficient Aperp h).toReal ≤ E * B * kPerp * G :=
    PerpendicularPositionLogCoefficient.perpendicular_position_coefficient_toReal_le_log_gain
      hd2 he heOne hLogOne upsilon hupsilon B tau Cv hB htau
  have epsilon_le_r : epsilon ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith [hupsilon.1] : 1 - upsilon ≤ (1 : ℝ)))
  have hscale : h ≤ 2 * r := by
    calc
      h ≤ r + r := add_le_add epsilon_le_r le_rfl
      _ = 2 * r := (two_mul r).symm
  have C_finite : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have sigma_finite : sigma ≠ ∞ := measure_ne_top _ _
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite)
      measure_closedBall_lt_top.ne
  have normal_A_finite : C * sigma * Anormal ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have near_finite : V * ENNReal.ofReal (2 * r) ≠ ∞ :=
    ENNReal.mul_ne_top V_finite ENNReal.ofReal_ne_top
  have shell_finite :
      ENNReal.ofReal N * ((C * sigma * Anormal) * ENNReal.ofReal (4 * r)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top normal_A_finite ENNReal.ofReal_ne_top)
  have tail_finite :
      (C * sigma * Anormal) * ENNReal.ofReal r * ENNReal.ofReal tau ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top normal_A_finite ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have normal_finite : coefficient Anormal r ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨near_finite, shell_finite⟩, tail_finite⟩
  have normal_width : coefficient Anormal h ≤ 2 * coefficient Anormal r :=
    coefficient_width_le_double V (C * sigma * Anormal)
      (ENNReal.ofReal N) (ENNReal.ofReal tau) r h hscale
  have enlarged_normal_bound : (coefficient Anormal h).toReal ≤
      E * B * (2 * kNormal) * G := by
    calc
      (coefficient Anormal h).toReal ≤ (2 * coefficient Anormal r).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) normal_finite) normal_width
      _ = 2 * (coefficient Anormal r).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      _ ≤ 2 * (E * B * kNormal * G) :=
        mul_le_mul_of_nonneg_left normal_bound (by norm_num)
      _ = E * B * (2 * kNormal) * G := by ring
  have hEB : 0 ≤ E * B := mul_nonneg (Real.rpow_nonneg he.le _) hB
  have hG : 0 ≤ G := Real.rpow_nonneg (abs_nonneg _) _
  have coefficient_mono {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
      E * B * k₁ * G ≤ E * B * k₂ * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hEB) hG
  rcases le_total (max Anormal Aperp) Afull with hfull | hother
  · rw [max_eq_left hfull]
    exact full_bound.trans (coefficient_mono (le_max_left _ _))
  · rw [max_eq_right hother]
    rcases le_total Aperp Anormal with hnormal | hperp
    · rw [max_eq_left hnormal]
      exact enlarged_normal_bound.trans
        (coefficient_mono ((le_max_left _ _).trans (le_max_right _ _)))
    · rw [max_eq_right hperp]
      exact perp_bound.trans
        (coefficient_mono ((le_max_right _ _).trans (le_max_right _ _)))

end

end Boltzmann.Estimates.UniformPositionPairLogCoefficient
