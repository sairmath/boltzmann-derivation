module

public import Boltzmann.HardSphere.TranslatedNormalSlabVolume
public import Boltzmann.HardSphere.PerpendicularVelocityVolume
public import Boltzmann.Estimates.TwoParticle

/-!
# Linear coefficients for bounded velocity slices

Locked arXiv:2408.07818v3, Proposition 9.2 proof,
printed pages 77--78, the position-tube cases following (9.21).

The exact ordinary-volume bounds become linear in a width delta in [0,2].
Their coefficients are c_d*2^(d-1), 2*(2R)^(d-1), and
(2R)*2^(2*d-3), respectively. Here c_d is the existing
`euclideanBallVolumeConstant`; all coefficients are written in ENNReal
without a lossy conversion or normalization. The normal bound is already
linear and needs no upper bound on delta. Only the perpendicular bound
requires d>=2; the other two hold in every positive dimension.

The centers and the fixed velocity are arbitrary. No argument divides by
delta or R, so zero widths, zero velocity radius, and d=2 are included.
These are volume/arithmetic consequences only. In particular a translated
slab does not imply a small collision flux. The actual source, signed-time
integration, and logarithmic position-gain estimate are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.LinearVelocitySliceCoefficients

open MeasureTheory
open HardSphere
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem power_le_two_pow_mul
    (x : ℝ≥0∞) (hx : x ≤ 2) (n : ℕ) (hn : 0 < n) :
    x ^ n ≤ (2 : ℝ≥0∞) ^ (n - 1) * x := by
  calc
    x ^ n = x ^ ((n - 1) + 1) :=
      congrArg (fun k : ℕ => x ^ k) (by omega)
    _ = x ^ (n - 1) * x := pow_succ x (n - 1)
    _ ≤ (2 : ℝ≥0∞) ^ (n - 1) * x :=
      mul_le_mul' (pow_le_pow_left' hx (n - 1)) le_rfl

/-- The actual Euclidean closed-ball volume is bounded by the existing
ball coefficient times 2^(d-1)*delta, uniformly in its center. -/
theorem volume_closedBall_le_linear
    {d : ℕ} (hd : 0 < d) (center : Velocity d) (delta : ℝ)
    (_hdelta : 0 ≤ delta) (hdeltaTwo : delta ≤ 2) :
    volume (Metric.closedBall center delta) ≤
      (euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)) *
        ENNReal.ofReal delta := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have width : ENNReal.ofReal delta ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hdeltaTwo
  calc
    _ = ENNReal.ofReal delta ^ d * euclideanBallVolumeConstant d := by
      rw [EuclideanSpace.volume_closedBall (Fin d) center delta, Fintype.card_fin]
      rfl
    _ ≤ ((2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal delta) *
        euclideanBallVolumeConstant d :=
      mul_le_mul' (power_le_two_pow_mul (ENNReal.ofReal delta) width d hd) le_rfl
    _ = _ := by ac_rfl

/-- A shifted normal slab already has a linear width bound. There is no
upper-width assumption and no bound on the fixed incoming velocity. -/
theorem volume_shifted_normal_velocity_le_linear
    {d : ℕ} (hd : 0 < d) (omega : CollisionNormal d) (v₁ : Velocity d)
    (alpha R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha| ≤ delta} ≤
      ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) *
        ENNReal.ofReal delta := by
  calc
    _ ≤ ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) :=
      TranslatedNormalSlabVolume.volume_shifted_normal_velocity_le
        hd omega v₁ alpha R delta hR hdelta
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := 2) (q := delta) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
      exact mul_right_comm (2 : ℝ≥0∞) (ENNReal.ofReal delta)
        (ENNReal.ofReal (2 * R) ^ (d - 1))

/-- In dimension at least two, the translated perpendicular-cylinder
bound is at most (2R)*2^(2*d-3)*delta when delta<=2. This includes d=2
and both zero-radius cases without cancellation. -/
theorem volume_perpendicular_velocity_le_linear
    {d : ℕ} (hd : 2 ≤ d) (omega : CollisionNormal d) (v₁ : Velocity d)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    (hdeltaTwo : delta ≤ 2) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖(v₁ - v₂) - (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) •
        (omega : Velocity d)‖ ≤ delta} ≤
      (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)) *
        ENNReal.ofReal delta := by
  have width : ENNReal.ofReal delta ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hdeltaTwo
  have transverse : 0 < d - 1 := by omega
  have powers :
      (2 : ℝ≥0∞) ^ (d - 1) * (2 : ℝ≥0∞) ^ ((d - 1) - 1) =
        (2 : ℝ≥0∞) ^ (2 * d - 3) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1) :=
      PerpendicularVelocityVolume.volume_perpendicular_velocity_le
        (by omega) omega v₁ R delta hR hdelta
    _ = ENNReal.ofReal (2 * R) *
        ((2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal delta ^ (d - 1)) := by
      rw [ENNReal.ofReal_mul (p := 2) (q := delta) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, mul_pow]
    _ ≤ ENNReal.ofReal (2 * R) * ((2 : ℝ≥0∞) ^ (d - 1) *
        ((2 : ℝ≥0∞) ^ ((d - 1) - 1) * ENNReal.ofReal delta)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (power_le_two_pow_mul (ENNReal.ofReal delta) width (d - 1) transverse))
    _ = (ENNReal.ofReal (2 * R) *
        ((2 : ℝ≥0∞) ^ (d - 1) * (2 : ℝ≥0∞) ^ ((d - 1) - 1))) *
        ENNReal.ofReal delta := by ac_rfl
    _ = _ := by rw [powers]

end

end Boltzmann.Estimates.LinearVelocitySliceCoefficients
