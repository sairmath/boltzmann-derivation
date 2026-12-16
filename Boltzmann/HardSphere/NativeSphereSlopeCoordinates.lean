module

public import Boltzmann.HardSphere.NativeSphereHeightCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Native unit-sphere slope coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed81,
the sphere-height calculation between (9.39) and (9.40). Starting from
the proved normal/perpendicular cone formula, this derives t=r*u by
actual real Lebesgue scaling. Native Tonelli and the exact positive-ray
power integral then give (1+u^2)^(-d/2), with no normalization of the
intrinsic perpendicular sphere. The SAME arbitrary measurable sphere
test is retained, and its integral may be infinite. In dimension two
the perpendicular sphere is the native two-point S0.

The subsequent slope-to-height substitution and any prescribed-height
trace or collision-source identification are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeSphereSlopeCoordinates

open MeasureTheory Set Metric NativeSphereHeightCoordinates
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem norm_slope_vector {d : ℕ} (n : CollisionNormal d) (u : ℝ)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    ‖u • (n : Velocity d) + ((theta :
      (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)‖ = Real.sqrt (1 + u ^ 2) := by
  have ht : ‖((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp theta.property
  have orth : inner ℝ (n : Velocity d)
      ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp theta.1.property
  have square := norm_add_sq_real (u • (n : Velocity d))
    (((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d))
  rw [real_inner_smul_left, orth, norm_smul, Real.norm_eq_abs,
    CollisionNormal.norm_coe, ht] at square
  have positive : 0 < 1 + u ^ 2 := by positivity
  have root := Real.sq_sqrt positive.le
  nlinarith [sq_abs u, norm_nonneg (u • (n : Velocity d) +
    ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)),
    Real.sqrt_nonneg (1 + u ^ 2)]

/-- The actual unit normal in slope coordinates. Its unit norm is proved
from the intrinsic perpendicular sphere, not supplied as a hypothesis. -/
def slopeChart {d : ℕ} (n : CollisionNormal d) (u : ℝ)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    CollisionNormal d :=
  ⟨(Real.sqrt (1 + u ^ 2))⁻¹ • (u • (n : Velocity d) +
      ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (Real.sqrt_pos.2 (by positivity)), norm_slope_vector,
      inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by positivity)))]⟩

private theorem measurable_slopeChart {d : ℕ} (n : CollisionNormal d) :
    Measurable (fun p : ℝ × Metric.sphere
      (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1 => slopeChart n p.1 p.2) := by
  unfold slopeChart
  fun_prop

private theorem measurable_cone {d : ℕ}
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    Measurable ((Metric.ball (0 : Velocity d) 1).indicator (coneLift H)) := by
  have direction : Measurable (fun x : ({0}ᶜ : Set (Velocity d)) =>
      H ((homeomorphUnitSphereProd (Velocity d)) x).1) :=
    hH.comp (measurable_fst.comp (homeomorphUnitSphereProd (Velocity d)).measurable)
  exact (direction.dite measurable_const (measurableSet_singleton _).compl).indicator
    measurableSet_ball

private theorem cone_positive_smul {d : ℕ} (H : CollisionNormal d → ℝ≥0∞)
    (omega : CollisionNormal d) {r : ℝ} (hr : 0 < r) :
    coneLift H (r • (omega : Velocity d)) = H omega := by
  have nonzero : (omega : Velocity d) ≠ 0 := by
    intro equal
    exact zero_ne_one (by simpa only [equal, norm_zero] using CollisionNormal.norm_coe omega)
  have member : r • (omega : Velocity d) ∈ ({0}ᶜ : Set (Velocity d)) := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      smul_ne_zero hr.ne' nonzero
  rw [coneLift, dite_eq_left member]
  congr 1
  apply Subtype.ext
  simp only [homeomorphUnitSphereProd_apply_fst_coe, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, CollisionNormal.norm_coe, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem lintegral_real_scale {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t : ℝ, f t) = ENNReal.ofReal r * ∫⁻ u : ℝ, f (r * u) := by
  calc
    _ = ∫⁻ t : ℝ, f t ∂(ENNReal.ofReal |r| •
        Measure.map (fun u : ℝ => r * u) volume) := by
      rw [Real.smul_map_volume_mul_left hr.ne']
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hf (measurable_const_mul r), abs_of_pos hr]
      rfl

private theorem radial_slope_integral {d : ℕ} (hd : 2 ≤ d)
    (n : CollisionNormal d) (u : ℝ)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1)
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    (d : ℝ≥0∞) *
      (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (d - 1)) *
        (Metric.ball (0 : Velocity d) 1).indicator (coneLift H)
          (r.1 • (u • (n : Velocity d) + ((theta :
            (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)))
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) =
      ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) * H (slopeChart n u theta) := by
  let b : ℝ := Real.sqrt (1 + u ^ 2)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  let cutoff : Ioi (0 : ℝ) := ⟨b⁻¹, inv_pos.mpr hb⟩
  let G : Velocity d → ℝ≥0∞ := (Metric.ball 0 1).indicator (coneLift H)
  let v : Velocity d := u • (n : Velocity d) +
    ((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d)
  have hv : ‖v‖ = b := norm_slope_vector n u theta
  have radialMeasurable : Measurable (fun r : Ioi (0 : ℝ) => G (r.1 • v)) :=
    (measurable_cone hH).comp (by fun_prop)
  have test : (fun r : Ioi (0 : ℝ) => G (r.1 • v)) =
      (Iio cutoff).indicator (fun _ => H (slopeChart n u theta)) := by
    funext r
    have member : r.1 • v ∈ Metric.ball 0 1 ↔ r < cutoff := by
      change ‖r.1 • v - 0‖ < 1 ↔ r.1 < b⁻¹
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hv]
      simpa only [one_div] using
        (lt_div_iff₀ hb : r.1 < 1 / b ↔ r.1 * b < 1).symm
    have factor : r.1 • v = (r.1 * b) • (slopeChart n u theta : Velocity d) := by
      change r.1 • v = (r.1 * b) • (b⁻¹ • v)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
    by_cases small : r < cutoff
    · rw [show G (r.1 • v) = coneLift H (r.1 • v) from
        Set.indicator_of_mem (member.mpr small) (coneLift H), factor,
        cone_positive_smul H _ (mul_pos r.2 hb),
        Set.indicator_of_mem (show r ∈ Iio cutoff from small)]
    · rw [show G (r.1 • v) = 0 from
        Set.indicator_of_notMem (fun h => small (member.mp h)) (coneLift H),
        Set.indicator_of_notMem (show r ∉ Iio cutoff from small)]
  have radiusIntegral :
      (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (d - 1)) * G (r.1 • v)
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) =
        H (slopeChart n u theta) * ENNReal.ofReal (b⁻¹ ^ d / (d : ℝ)) := by
    refine (lintegral_withDensity_eq_lintegral_mul
      (volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
      (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1)))
      (by fun_prop) radialMeasurable).symm.trans ?_
    change (∫⁻ r : Ioi (0 : ℝ), G (r.1 • v) ∂Measure.volumeIoiPow (d - 1)) = _
    rw [test, lintegral_indicator_const measurableSet_Iio, Measure.volumeIoiPow_apply_Iio]
    have dimension : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), dimension]
  have power : b⁻¹ ^ d = (1 + u ^ 2) ^ (-((d : ℝ) / 2)) := by
    rw [inv_pow, ← Real.rpow_natCast, show b = Real.sqrt (1 + u ^ 2) from rfl,
      Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + u ^ 2),
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + u ^ 2)]
    congr 1
    ring
  have positiveDimension : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  change (d : ℝ≥0∞) *
    (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (d - 1)) * G (r.1 • v)
      ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) = _
  rw [radiusIntegral, power, ENNReal.ofReal_div_of_pos positiveDimension,
    ENNReal.ofReal_natCast, div_eq_mul_inv]
  calc
    _ = ((d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) *
        (ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) *
          H (slopeChart n u theta)) := by ac_rfl
    _ = _ := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast (show d ≠ 0 by omega))
        (by simp), one_mul]

/-- Exact native slope disintegration, for the SAME arbitrary measurable
sphere test. No finite-integral or conditional-law hypothesis is required.
The intrinsic perpendicular sphere is unnormalized, including d=2. -/
theorem lintegral_sphere_eq_slope
    {d : ℕ} (hd : 2 ≤ d) (n : CollisionNormal d)
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ omega, H omega ∂collisionSphereMeasure d) =
      ∫⁻ u : ℝ, ∫⁻ theta : Metric.sphere
          (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
        ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) * H (slopeChart n u theta)
        ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere) := by
  let P := (Submodule.span ℝ {(n : Velocity d)})ᗮ
  let S := Metric.sphere (0 : P) 1
  let μr : Measure (Ioi (0 : ℝ)) := volume.comap Subtype.val
  let σ : Measure S := (volume : Measure P).toSphere
  have radialZero : μr = Measure.volumeIoiPow 0 := by
    simp [μr, Measure.volumeIoiPow]
  let : SigmaFinite μr := by rw [radialZero]; infer_instance
  let : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  let G : Velocity d → ℝ≥0∞ := (Metric.ball 0 1).indicator (coneLift H)
  have hG : Measurable G := measurable_cone hH
  let A : (ℝ × S) × Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.2.1 ^ (d - 2)) *
      G (p.1.1 • (n : Velocity d) + p.2.1 • ((p.1.2 : P) : Velocity d))
  have hA : Measurable A := by
    apply Measurable.mul (by fun_prop) (hG.comp ?_)
    fun_prop
  have integrated := hA.lintegral_prod_right' (ν := μr)
  have reorder :
      (∫⁻ t : ℝ, ∫⁻ theta : S, ∫⁻ r : Ioi (0 : ℝ), A ((t, theta), r) ∂μr ∂σ) =
      ∫⁻ theta : S, (∫⁻ r : Ioi (0 : ℝ),
        (∫⁻ t : ℝ, A ((t, theta), r)) ∂μr) ∂σ := by
    rw [lintegral_lintegral_swap integrated.aemeasurable]
    apply lintegral_congr
    intro theta
    have sectionMeasurable : Measurable (fun p : ℝ × Ioi (0 : ℝ) => A ((p.1, theta), p.2)) :=
      hA.comp (by fun_prop)
    exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
  let B : S → Ioi (0 : ℝ) → ℝ → ℝ≥0∞ := fun theta r u =>
    ENNReal.ofReal (r.1 ^ (d - 1)) *
      G (r.1 • (u • (n : Velocity d) + ((theta : P) : Velocity d)))
  have scale (theta : S) (r : Ioi (0 : ℝ)) :
      (∫⁻ t : ℝ, A ((t, theta), r)) = ∫⁻ u : ℝ, B theta r u := by
    have sectionMeasurable : Measurable (fun t : ℝ => A ((t, theta), r)) :=
      hA.comp (by fun_prop)
    rw [lintegral_real_scale r.2 sectionMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro u
    have radiusPower : r.1 * r.1 ^ (d - 2) = r.1 ^ (d - 1) := by
      rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
    have point : (r.1 * u) • (n : Velocity d) + r.1 • ((theta : P) : Velocity d) =
        r.1 • (u • (n : Velocity d) + ((theta : P) : Velocity d)) := by
      rw [smul_add, smul_smul]
    change ENNReal.ofReal r.1 * (ENNReal.ofReal (r.1 ^ (d - 2)) * _) = _
    rw [← mul_assoc, ← ENNReal.ofReal_mul r.2.le, radiusPower, point]
  have swapRadial (theta : S) :
      (∫⁻ r : Ioi (0 : ℝ), (∫⁻ u : ℝ, B theta r u) ∂μr) =
        ∫⁻ u : ℝ, ∫⁻ r : Ioi (0 : ℝ), B theta r u ∂μr := by
    have hB : Measurable (fun p : Ioi (0 : ℝ) × ℝ => B theta p.1 p.2) := by
      apply Measurable.mul (by fun_prop) (hG.comp ?_)
      fun_prop
    exact lintegral_lintegral_swap hB.aemeasurable
  have finalMeasurable : Measurable (fun p : ℝ × S =>
      ENNReal.ofReal ((1 + p.1 ^ 2) ^ (-((d : ℝ) / 2))) * H (slopeChart n p.1 p.2)) :=
    (by fun_prop : Measurable (fun p : ℝ × S =>
      ENNReal.ofReal ((1 + p.1 ^ 2) ^ (-((d : ℝ) / 2))))).mul
        (hH.comp (measurable_slopeChart n))
  calc
    _ = (d : ℝ≥0∞) * ∫⁻ t : ℝ, ∫⁻ theta : S,
        ∫⁻ r : Ioi (0 : ℝ), A ((t, theta), r) ∂μr ∂σ :=
      lintegral_sphere_eq_normal_perpendicular_polar_cone hd n hH
    _ = (d : ℝ≥0∞) * ∫⁻ theta : S, (∫⁻ r : Ioi (0 : ℝ),
        (∫⁻ t : ℝ, A ((t, theta), r)) ∂μr) ∂σ := congrArg _ reorder
    _ = (d : ℝ≥0∞) * ∫⁻ theta : S, (∫⁻ r : Ioi (0 : ℝ),
        (∫⁻ u : ℝ, B theta r u) ∂μr) ∂σ := by simp_rw [scale]
    _ = (d : ℝ≥0∞) * ∫⁻ theta : S, (∫⁻ u : ℝ,
        ∫⁻ r : Ioi (0 : ℝ), B theta r u ∂μr) ∂σ := by simp_rw [swapRadial]
    _ = ∫⁻ theta : S, (∫⁻ u : ℝ,
        (d : ℝ≥0∞) * ∫⁻ r : Ioi (0 : ℝ), B theta r u ∂μr) ∂σ := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      apply lintegral_congr
      intro theta
      exact (lintegral_const_mul' _ _ (by simp)).symm
    _ = ∫⁻ theta : S, (∫⁻ u : ℝ,
        ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) * H (slopeChart n u theta)) ∂σ := by
      apply lintegral_congr
      intro theta
      apply lintegral_congr
      intro u
      exact radial_slope_integral hd n u theta hH
    _ = _ := (lintegral_lintegral_swap finalMeasurable.aemeasurable).symm

end

end Boltzmann.HardSphere.NativeSphereSlopeCoordinates
