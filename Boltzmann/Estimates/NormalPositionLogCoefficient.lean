module

public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Exact logarithmic coefficient for the normal-position tube bound

Locked arXiv:2408.07818v3, Proposition 9.2,
the position-tube proof on printed pages 77--78 and the fixed-constant
convention on printed page 14.

This is a numeric consumer of the literal C first-top-position source
coefficient with rho=h=r=epsilon^(1-upsilon), R=abs(log epsilon)^Cv and
interval mass ofReal tau. The normal tube has no epsilon enlargement.
The near term is exactly 4*B*sphereMass*c_d*r*R^(d+1), while the normal
slice coefficient is exactly B*sphereMass*2^(d+1)*R^d. The existing ball
constant therefore occurs only in the near term, not in the slab term.

Every ENNReal summand is proved finite before converting the sum to real
numbers. The support exponent Cv remains an arbitrary REAL number: both
R^d and R^(d+1) are bounded by L^((d+1)*max 0 Cv), where L=abs(log epsilon)
is at least one. The final coefficient depends only on d and the fixed
real tau; the epsilon gain and the complete logarithmic exponent remain
explicit. There is no source, test, L1 premise, or threshold-absorption
claim in this purely numeric statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.NormalPositionLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem real_coefficient_majorant
    (d : ℕ) (B sigma c tau r N R E G L k : ℝ)
    (hB : 0 ≤ B) (hsigma : 0 ≤ sigma) (hc : 0 ≤ c) (htau : 0 ≤ tau)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hL : 1 ≤ L) (r_gain : r ≤ E) (count : N ≤ k * L)
    (radius_d : R ^ d ≤ G) (radius_succ : R ^ (d + 1) ≤ G) :
    B * sigma * (4 * c * r * R ^ (d + 1) +
      (2 : ℝ) ^ (d + 1) * r * R ^ d * (4 * N + tau)) ≤
      E * B * (sigma * (4 * c + (2 : ℝ) ^ (d + 1) * (4 * k + tau))) *
        (G * L) := by
  have grow : G ≤ G * L := by
    calc
      G = G * 1 := (mul_one G).symm
      _ ≤ G * L := mul_le_mul_of_nonneg_left hL hG
  have near : 4 * c * r * R ^ (d + 1) ≤ 4 * c * E * (G * L) := by
    calc
      _ = (4 * c) * (r * R ^ (d + 1)) := by ring
      _ ≤ (4 * c) * (E * G) := mul_le_mul_of_nonneg_left
        (mul_le_mul r_gain radius_succ (pow_nonneg hR _) hE)
        (mul_nonneg (by norm_num) hc)
      _ ≤ (4 * c) * (E * (G * L)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left grow hE) (mul_nonneg (by norm_num) hc)
      _ = _ := by ring
  have bracket : 4 * N + tau ≤ (4 * k + tau) * L := by
    calc
      _ ≤ 4 * (k * L) + tau * L := add_le_add
        (mul_le_mul_of_nonneg_left count (by norm_num))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL htau)
      _ = _ := by ring
  have radius_width : r * R ^ d ≤ E * G :=
    mul_le_mul r_gain radius_d (pow_nonneg hR _) hE
  have far : (2 : ℝ) ^ (d + 1) * r * R ^ d * (4 * N + tau) ≤
      E * (G * L) * ((2 : ℝ) ^ (d + 1) * (4 * k + tau)) := by
    calc
      _ = (2 : ℝ) ^ (d + 1) * ((r * R ^ d) * (4 * N + tau)) := by ring
      _ ≤ (2 : ℝ) ^ (d + 1) * ((E * G) * ((4 * k + tau) * L)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul radius_width bracket
            (add_nonneg (mul_nonneg (by norm_num) hN) htau) (mul_nonneg hE hG))
          (pow_nonneg (by norm_num) _)
      _ = _ := by ring
  calc
    _ ≤ B * sigma * (4 * c * E * (G * L) +
        E * (G * L) * ((2 : ℝ) ^ (d + 1) * (4 * k + tau))) :=
      mul_le_mul_of_nonneg_left (add_le_add near far) (mul_nonneg hB hsigma)
    _ = _ := by ring

/-- The exact finite normal-position coefficient has an epsilon gain and
a real logarithmic bound, with the ball constant only in its near term.
The velocity-support exponent is not assumed nonnegative or integral. -/
theorem normal_position_coefficient_toReal_le_log_gain
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (B tau Cv : ℝ) (hB : 0 ≤ B) (htau : 0 ≤ tau) :
    let L := |Real.log epsilon|
    let r := epsilon ^ (1 - upsilon)
    let R := L ^ Cv
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * r)) +
      A * ENNReal.ofReal r * ENNReal.ofReal tau
    K.toReal ≤ epsilon ^ upsilon * B *
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (4 * (euclideanBallVolumeConstant d).toReal +
          (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + tau))) *
      L ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let L := |Real.log epsilon|
  let r := epsilon ^ (1 - upsilon)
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
  have hR : 0 ≤ R := Real.rpow_nonneg hL.le Cv
  have hE : 0 ≤ E := Real.rpow_nonneg he.le upsilon
  have hG : 0 ≤ G := Real.rpow_nonneg hL.le p
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 0 ≤ N := add_nonneg zero_le_one
    (div_nonneg (abs_nonneg _) hlogTwo.le)
  have r_gain : r ≤ E := Real.rpow_le_rpow_of_exponent_ge he heOne
    (by linarith [hupsilon.2] : upsilon ≤ 1 - upsilon)
  have log_r : |Real.log r| = (1 - upsilon) * L := by
    dsimp only [r, L]
    rw [Real.log_rpow he, abs_mul, abs_of_nonneg (by linarith [hupsilon.2])]
  have log_r_le : |Real.log r| ≤ L := by
    rw [log_r]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith [hupsilon.1] : 1 - upsilon ≤ 1) hL.le
  have count : N ≤ k * L := by
    calc
      N ≤ L + L / Real.log 2 :=
        add_le_add hLogOne (div_le_div_of_nonneg_right log_r_le hlogTwo.le)
      _ = k * L := by dsimp only [k]; ring
  have max_nonnegative : 0 ≤ max 0 Cv := le_max_left _ _
  have exponent_d : Cv * (d : ℝ) ≤ p := by
    calc
      _ ≤ max 0 Cv * (d : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 Cv) (Nat.cast_nonneg d)
      _ ≤ max 0 Cv * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) max_nonnegative
      _ = p := by dsimp only [p]; ring
  have radius_d : R ^ d ≤ G := by
    have power_identity : R ^ d = L ^ (Cv * (d : ℝ)) :=
      (Real.rpow_mul_natCast hL.le Cv d).symm
    rw [power_identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent_d
  have exponent_succ : Cv * ((d : ℝ) + 1) ≤ p := by
    calc
      _ ≤ max 0 Cv * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 Cv) (by positivity)
      _ = p := by dsimp only [p]; ring
  have radius_succ : R ^ (d + 1) ≤ G := by
    have power_identity : R ^ (d + 1) = L ^ (Cv * ((d : ℝ) + 1)) := by
      simpa only [R, Nat.cast_add, Nat.cast_one] using
        (Real.rpow_mul_natCast hL.le Cv (d + 1)).symm
    rw [power_identity]
    exact Real.rpow_le_rpow_of_exponent_le hLogOne exponent_succ
  have ball_volume :
      (volume (Metric.closedBall (0 : Velocity d) R)).toReal = c * R ^ d := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) R, Fintype.card_fin]
    change ((ENNReal.ofReal R) ^ d * euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
    exact mul_comm _ _
  have normal_power : (2 * R) * (2 * (2 * R) ^ (d - 1)) =
      (2 : ℝ) ^ (d + 1) * R ^ d := by
    have exponent : (d - 1) + 1 = d := by omega
    calc
      _ = 2 * ((2 * R) ^ (d - 1) * (2 * R)) := by ring
      _ = 2 * (2 * R) ^ d := by rw [← pow_succ, exponent]
      _ = _ := by rw [mul_pow, pow_succ]; ring
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
    ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1))
  let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
    ENNReal.ofReal N * (A * ENNReal.ofReal (4 * r)) +
    A * ENNReal.ofReal r * ENNReal.ofReal tau
  have C_finite : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have sphere_finite : HardSphere.collisionSphereMeasure d Set.univ ≠ ∞ :=
    measure_ne_top _ _
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sphere_finite)
      measure_closedBall_lt_top.ne
  have A_finite : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sphere_finite)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have near_finite : V * ENNReal.ofReal (2 * r) ≠ ∞ :=
    ENNReal.mul_ne_top V_finite ENNReal.ofReal_ne_top
  have shell_finite : ENNReal.ofReal N * (A * ENNReal.ofReal (4 * r)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)
  have tail_finite : A * ENNReal.ofReal r * ENNReal.ofReal tau ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have V_real : V.toReal = 2 * B * sigma * c * R ^ (d + 1) := by
    simp only [V, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR), ball_volume]
    rw [pow_succ]
    dsimp only [sigma, c]
    ring
  have A_real : A.toReal = B * sigma * (2 : ℝ) ^ (d + 1) * R ^ d := by
    simp only [A, C, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)]
    change B * (2 * R) * sigma * (2 * (2 * R) ^ (d - 1)) = _
    calc
      _ = B * sigma * ((2 * R) * (2 * (2 * R) ^ (d - 1))) := by ring
      _ = _ := by rw [normal_power]; ring
  have real_coefficient : K.toReal = B * sigma *
      (4 * c * r * R ^ (d + 1) + (2 : ℝ) ^ (d + 1) * r * R ^ d * (4 * N + tau)) := by
    dsimp only [K]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨near_finite, shell_finite⟩)
        tail_finite, ENNReal.toReal_add near_finite shell_finite]
    simp only [ENNReal.toReal_mul, V_real, A_real,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le),
      ENNReal.toReal_ofReal hN,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr.le),
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal htau]
    ring
  have bounded := real_coefficient_majorant d B sigma c tau r N R E G L k
    hB ENNReal.toReal_nonneg ENNReal.toReal_nonneg htau hN hR hE hG hLogOne
    r_gain count radius_d radius_succ
  have power_product : G * L = L ^ (p + 1) :=
    (Real.rpow_add_one hL.ne' p).symm
  calc
    K.toReal = B * sigma * (4 * c * r * R ^ (d + 1) +
        (2 : ℝ) ^ (d + 1) * r * R ^ d * (4 * N + tau)) := real_coefficient
    _ ≤ E * B * (sigma * (4 * c + (2 : ℝ) ^ (d + 1) * (4 * k + tau))) *
        (G * L) := bounded
    _ = _ := by rw [power_product]

end

end Boltzmann.Estimates.NormalPositionLogCoefficient
