module

public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Exact logarithmic coefficient for the bottom-position tube bound

Locked arXiv:2408.07818v3, Proposition 9.2,
the position-tube proof on printed pages 77--78 and the fixed-constant
convention on printed page 14.

This is only a numeric consumer of the displayed finite coefficient in
the actual bottom-position source estimate. The actual interval mass is
written as ofReal tau, ready for its separately proved original-D width
identity. No source, test, domain or integrability package is introduced.

For L=abs(log epsilon)>=1, r=epsilon^(1-upsilon), h=epsilon+r and R=L^Cv,
the proof computes the ENNReal coefficient's real value exactly. The
inequalities epsilon<=r, r<=epsilon^upsilon and h<=2r are derived. The
dyadic count is at most (1+1/log 2)*L. Arbitrary REAL Cv is retained:
both R and R^(d+1) are bounded by L^((d+1)*max 0 Cv), explicitly handling
negative Cv without silently imposing a sign or rounding an exponent.

The resulting coefficient is exactly
sphereMass*c_d*(4+2^d*(8*(1+1/log 2)+2*tau)). It is fixed by d and tau,
not by epsilon, Q, B, the centers or Cv. A later original-source wrapper
may absorb it into one more logarithmic power at its explicit threshold.
There is no inverse epsilon factor and no normalization of sphere volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BottomPositionLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem real_coefficient_majorant
    (d : ℕ) (B sigma c tau r h N R E G L k : ℝ)
    (hB : 0 ≤ B) (hsigma : 0 ≤ sigma) (hc : 0 ≤ c) (htau : 0 ≤ tau)
    (hh : 0 ≤ h) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hL : 1 ≤ L)
    (r_gain : r ≤ E) (h_gain : h ≤ 2 * E) (count : N ≤ k * L)
    (radius : R ≤ G) (radius_power : R ^ (d + 1) ≤ G) :
    B * sigma * c *
        (4 * r * R ^ (d + 1) + (2 : ℝ) ^ d * R * h * (4 * N + tau)) ≤
      E * B * (sigma * c * (4 + (2 : ℝ) ^ d * (8 * k + 2 * tau))) * (G * L) := by
  have grow : G ≤ G * L := by
    calc
      G = G * 1 := (mul_one G).symm
      _ ≤ G * L := mul_le_mul_of_nonneg_left hL hG
  have near : 4 * r * R ^ (d + 1) ≤ 4 * E * (G * L) := by
    calc
      _ = 4 * (r * R ^ (d + 1)) := by ring
      _ ≤ 4 * (E * G) := mul_le_mul_of_nonneg_left
        (mul_le_mul r_gain radius_power (pow_nonneg hR _) hE) (by norm_num)
      _ ≤ 4 * (E * (G * L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left grow hE) (by norm_num)
      _ = _ := by ring
  have bracket : 4 * N + tau ≤ (4 * k + tau) * L := by
    calc
      _ ≤ 4 * (k * L) + tau * L := add_le_add
        (mul_le_mul_of_nonneg_left count (by norm_num))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL htau)
      _ = _ := by ring
  have radius_width : R * h ≤ G * (2 * E) :=
    mul_le_mul radius h_gain hh hG
  have far : (2 : ℝ) ^ d * R * h * (4 * N + tau) ≤
      E * (G * L) * ((2 : ℝ) ^ d * (8 * k + 2 * tau)) := by
    calc
      _ = (2 : ℝ) ^ d * ((R * h) * (4 * N + tau)) := by ring
      _ ≤ (2 : ℝ) ^ d * ((G * (2 * E)) * ((4 * k + tau) * L)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul radius_width bracket
            (add_nonneg (mul_nonneg (by norm_num) hN) htau)
            (mul_nonneg hG (mul_nonneg (by norm_num) hE)))
          (pow_nonneg (by norm_num) d)
      _ = _ := by ring
  calc
    _ ≤ B * sigma * c *
        (4 * E * (G * L) + E * (G * L) * ((2 : ℝ) ^ d * (8 * k + 2 * tau))) :=
      mul_le_mul_of_nonneg_left (add_le_add near far)
        (mul_nonneg (mul_nonneg hB hsigma) hc)
    _ = _ := by ring

/-- The literal finite bottom-position coefficient has an explicit
epsilon gain and real logarithmic exponent for every real velocity-support
exponent. The coefficient depends only on the physical dimension and the
fixed real interval width; no physical or source premise is supplied. -/
theorem bottom_position_coefficient_toReal_le_log_gain
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (B tau Cv : ℝ) (hB : 0 ≤ B) (htau : 0 ≤ tau) :
    let L := |Real.log epsilon|
    let r := epsilon ^ (1 - upsilon)
    let h := epsilon + r
    let R := L ^ Cv
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      (euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * ENNReal.ofReal tau
    K.toReal ≤ epsilon ^ upsilon * B *
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * tau))) *
      L ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let L := |Real.log epsilon|
  let r := epsilon ^ (1 - upsilon)
  let h := epsilon + r
  let R := L ^ Cv
  let N := 1 + |Real.log r| / Real.log 2
  let k := 1 + 1 / Real.log 2
  let E := epsilon ^ upsilon
  let p := ((d : ℝ) + 1) * max 0 Cv
  let G := L ^ p
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (euclideanBallVolumeConstant d).toReal
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have hh : 0 ≤ h := add_nonneg he.le hr.le
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cv
  have hE : 0 ≤ E := Real.rpow_nonneg he.le upsilon
  have hG : 0 ≤ G := Real.rpow_nonneg hL.le p
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 ≤ N := add_nonneg zero_le_one
    (div_nonneg (abs_nonneg _) hlogTwo.le)
  have epsilon_le_r : epsilon ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith [hupsilon.1] : 1 - upsilon ≤ (1 : ℝ)))
  have r_gain : r ≤ E := Real.rpow_le_rpow_of_exponent_ge he heOne
    (by linarith [hupsilon.2] : upsilon ≤ 1 - upsilon)
  have h_gain : h ≤ 2 * E := by
    calc
      h ≤ r + r := add_le_add epsilon_le_r le_rfl
      _ = 2 * r := (two_mul r).symm
      _ ≤ 2 * E := mul_le_mul_of_nonneg_left r_gain (by norm_num)
  have log_r : |Real.log r| = (1 - upsilon) * L := by
    dsimp only [r, L]
    rw [Real.log_rpow he, abs_mul, abs_of_nonneg (by linarith [hupsilon.2])]
  have log_r_le : |Real.log r| ≤ L := by
    rw [log_r]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right
        (by linarith [hupsilon.1] : 1 - upsilon ≤ 1) hL.le
  have count : N ≤ k * L := by
    calc
      N ≤ L + L / Real.log 2 :=
        add_le_add hLogOne (div_le_div_of_nonneg_right log_r_le hlogTwo.le)
      _ = k * L := by dsimp only [k]; ring
  have max_nonnegative : 0 ≤ max 0 Cv := le_max_left _ _
  have dimension_nonnegative : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have exponent_radius : Cv ≤ p := by
    calc
      Cv ≤ max 0 Cv := le_max_right _ _
      _ = 1 * max 0 Cv := (one_mul _).symm
      _ ≤ ((d : ℝ) + 1) * max 0 Cv :=
        mul_le_mul_of_nonneg_right (by linarith) max_nonnegative
  have radius : R ≤ G := Real.rpow_le_rpow_of_exponent_le hLogOne exponent_radius
  have exponent_power : Cv * ((d : ℝ) + 1) ≤ p := by
    calc
      _ ≤ max 0 Cv * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 Cv) (by positivity)
      _ = p := by dsimp only [p]; ring
  have radius_power : R ^ (d + 1) ≤ G := by
    have power_identity : R ^ (d + 1) = L ^ (Cv * ((d : ℝ) + 1)) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using
        (Real.rpow_mul_natCast hL.le Cv (d + 1)).symm
    rw [power_identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent_power
  have ball_volume :
      (volume (Metric.closedBall (0 : Velocity d) R)).toReal = c * R ^ d := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) R, Fintype.card_fin]
    change ((ENNReal.ofReal R) ^ d * euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
    exact mul_comm _ _
  have two_power : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    calc
      _ = (2 : ℝ) ^ ((d - 1) + 1) := (pow_succ' (2 : ℝ) (d - 1)).symm
      _ = _ := congrArg (fun n : ℕ => (2 : ℝ) ^ n) (by omega)
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
    (euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1))
  let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
    ENNReal.ofReal N * (A * ENNReal.ofReal (4 * h)) +
    A * ENNReal.ofReal h * ENNReal.ofReal tau
  have C_finite : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have sphere_finite : HardSphere.collisionSphereMeasure d Set.univ ≠ ∞ :=
    measure_ne_top _ _
  have c_finite : euclideanBallVolumeConstant d ≠ ∞ := ENNReal.ofReal_ne_top
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sphere_finite)
      measure_closedBall_lt_top.ne
  have A_finite : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sphere_finite)
      (ENNReal.mul_ne_top c_finite (ENNReal.pow_ne_top (by norm_num)))
  have near_finite : V * ENNReal.ofReal (2 * r) ≠ ∞ :=
    ENNReal.mul_ne_top V_finite ENNReal.ofReal_ne_top
  have shell_finite : ENNReal.ofReal N * (A * ENNReal.ofReal (4 * h)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)
  have tail_finite : A * ENNReal.ofReal h * ENNReal.ofReal tau ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have real_coefficient : K.toReal = B * sigma * c *
      (4 * r * R ^ (d + 1) + (2 : ℝ) ^ d * R * h * (4 * N + tau)) := by
    dsimp only [K]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨near_finite, shell_finite⟩)
        tail_finite, ENNReal.toReal_add near_finite shell_finite]
    simp only [V, A, C, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le),
      ENNReal.toReal_ofReal hN,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hh),
      ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal htau, ball_volume]
    rw [pow_succ, ← two_power]
    dsimp only [sigma, c]
    ring
  have bounded := real_coefficient_majorant d B sigma c tau r h N R E G L k
    hB ENNReal.toReal_nonneg ENNReal.toReal_nonneg htau hh hN hR
    hE hG hLogOne r_gain h_gain count radius radius_power
  have power_product : G * L = L ^ (p + 1) := by
    exact (Real.rpow_add_one hL.ne' p).symm
  calc
    K.toReal = B * sigma * c *
        (4 * r * R ^ (d + 1) + (2 : ℝ) ^ d * R * h * (4 * N + tau)) := real_coefficient
    _ ≤ E * B * (sigma * c * (4 + (2 : ℝ) ^ d * (8 * k + 2 * tau))) *
        (G * L) := bounded
    _ = _ := by rw [power_product]

end

end Boltzmann.Estimates.BottomPositionLogCoefficient
