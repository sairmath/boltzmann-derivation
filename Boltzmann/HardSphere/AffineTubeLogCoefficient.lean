module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A native velocity-ball and affine-tube logarithmic coefficient bound

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step after (9.28),
complete printed pages 78--79.

The actual Euclidean velocity ball maps into its literal coordinate box
under the proved volume-preserving WithLp identification. Its native
volume is therefore at most (2R)^d, with R=0 retained. Substituting this
bound into the exact logarithmic polar coefficient gives the displayed
real polynomial coefficient inside ofReal. The outer ENNReal factor is
neither canceled nor assumed finite. No dyadic or real exponent is rounded.

This is only the numerical specialization of a native volume bound; it
does not assert a two-atom source identity or Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.AffineTubeLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The native Euclidean velocity ball is contained in a volume-preserving
coordinate box of side length 2R. Zero radius and dimension are retained. -/
theorem volume_velocity_closedBall_le_box
    (d : ℕ) (R : ℝ) (_hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : Velocity d) R) ≤
      ENNReal.ofReal (2 * R) ^ d := by
  classical
  let T : Velocity d → (Fin d → ℝ) := WithLp.ofLp
  let lower : Fin d → ℝ := fun _ => -R
  let upper : Fin d → ℝ := fun _ => R
  have preserving : MeasurePreserving T
      (volume : Measure (Velocity d)) (volume : Measure (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin d)
  have contained : Metric.closedBall (0 : Velocity d) R ⊆
      T ⁻¹' Set.Icc lower upper := by
    intro v hv
    have norm_bound : ‖v‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    have coordinates (j : Fin d) : lower j ≤ T v j ∧ T v j ≤ upper j := by
      have coordinate_bound : |v j| ≤ R := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v j).trans norm_bound
      exact abs_le.mp coordinate_bound
    exact ⟨fun j => (coordinates j).1, fun j => (coordinates j).2⟩
  have length (j : Fin d) : upper j - lower j = 2 * R := by
    dsimp only [upper, lower]
    ring
  calc
    _ ≤ volume (T ⁻¹' Set.Icc lower upper) := measure_mono contained
    _ = volume (Set.Icc lower upper) :=
      preserving.measure_preimage measurableSet_Icc.nullMeasurableSet
    _ = ∏ j : Fin d, ENNReal.ofReal (upper j - lower j) := Real.volume_Icc_pi
    _ = ENNReal.ofReal (2 * R) ^ d := by
      simp only [length, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Specialize the logarithmic polar bound to its actual velocity-ball
volume and slab coefficient, retaining the arbitrary outer ENNReal factor. -/
theorem affine_tube_log_coefficient_le
    (d : ℕ) (D : ℝ≥0∞) (R : ℝ) (hR : 0 ≤ R)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    let L : ℝ := 1 + Real.log (delta⁻¹) / Real.log 2
    D * (volume (Metric.closedBall (0 : Velocity d) R) * ENNReal.ofReal delta +
      (2 : ℝ≥0∞) * ENNReal.ofReal L *
        (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) ≤
      D * ENNReal.ofReal
        (delta * ((2 * R) ^ d + 4 * L * (2 * R) ^ (d - 1))) := by
  let L : ℝ := 1 + Real.log (delta⁻¹) / Real.log 2
  have log_nonnegative : 0 ≤ Real.log (delta⁻¹) := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hdelta.le hdeltaOne)
  have L_nonnegative : 0 ≤ L :=
    add_nonneg zero_le_one
      (div_nonneg log_nonnegative (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have radius_nonnegative : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have twice_delta : ENNReal.ofReal (2 * delta) =
      (2 : ℝ≥0∞) * ENNReal.ofReal delta := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have scalar_identity :
      ENNReal.ofReal (2 * R) ^ d * ENNReal.ofReal delta +
        (2 : ℝ≥0∞) * ENNReal.ofReal L *
          (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)) =
        ENNReal.ofReal
          (delta * ((2 * R) ^ d + 4 * L * (2 * R) ^ (d - 1))) := by
    rw [twice_delta, ENNReal.ofReal_mul hdelta.le,
      ENNReal.ofReal_add (pow_nonneg radius_nonnegative d)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) L_nonnegative)
          (pow_nonneg radius_nonnegative (d - 1))),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) L_nonnegative),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_pow radius_nonnegative d,
      ENNReal.ofReal_pow radius_nonnegative (d - 1)]
    norm_num only [ENNReal.ofReal_ofNat]
    ring
  calc
    _ ≤ D * (ENNReal.ofReal (2 * R) ^ d * ENNReal.ofReal delta +
        (2 : ℝ≥0∞) * ENNReal.ofReal L *
          (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) :=
      mul_le_mul_right
        (add_le_add
          (mul_le_mul_left (volume_velocity_closedBall_le_box d R hR)
            (ENNReal.ofReal delta)) le_rfl) D
    _ = _ := congrArg (fun value : ℝ≥0∞ => D * value) scalar_identity

end

end Boltzmann.HardSphere.AffineTubeLogCoefficient
