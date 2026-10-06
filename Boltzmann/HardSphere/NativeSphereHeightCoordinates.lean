module

public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Native sphere cones in normal/perpendicular polar coordinates



Locked arXiv:2408.07818v3, complete Proposition 9.3(2), printed 79--82,
especially the sphere-height step between (9.39) and (9.40), printed 81.

This bounded prerequisite proves an exact native measure step, not an
assumed sphere-height law: an arbitrary measurable nonnegative sphere
test equals dimension times its unit-cone integral, expressed using the
actual normal coordinate, intrinsic perpendicular sphere, and radial
density r^(d-2). The test may be infinite. No sphere probability
normalization, measurable-family hypothesis, or conditional source is
introduced. In dimension two the perpendicular sphere is genuinely S0
with the normalization induced by one-dimensional native volume.

The further substitutions t=r*u and u=s/sqrt(1-s^2), yielding the height
density (1-s^2)^((d-3)/2), remain to be proved. No prescribed-height
conditional identity, Dirac-as-function formula, or collision-source
identification is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeSphereHeightCoordinates

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The same sphere observable extended homogeneously off the origin.
The value at zero is explicitly zero and carries no conditional meaning. -/
def coneLift {d : ℕ} (H : CollisionNormal d → ℝ≥0∞)
    (x : Velocity d) : ℝ≥0∞ :=
  if hx : x ∈ ({0}ᶜ : Set (Velocity d)) then
    H ((homeomorphUnitSphereProd (Velocity d)) ⟨x, hx⟩).1
  else 0

private theorem measurable_coneLift {d : ℕ}
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    Measurable (coneLift H) := by
  have direction : Measurable (fun x : ({0}ᶜ : Set (Velocity d)) =>
      H ((homeomorphUnitSphereProd (Velocity d)) x).1) :=
    hH.comp (measurable_fst.comp (homeomorphUnitSphereProd (Velocity d)).measurable)
  exact direction.dite measurable_const (measurableSet_singleton _).compl

private theorem coneLift_positive_smul {d : ℕ}
    (H : CollisionNormal d → ℝ≥0∞) (omega : CollisionNormal d)
    {r : ℝ} (hr : 0 < r) :
    coneLift H (r • (omega : Velocity d)) = H omega := by
  have nonzero : (omega : Velocity d) ≠ 0 := by
    intro equal
    have unit := CollisionNormal.norm_coe omega
    rw [equal, norm_zero] at unit
    exact zero_ne_one unit
  have member : r • (omega : Velocity d) ∈ ({0}ᶜ : Set (Velocity d)) := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      smul_ne_zero hr.ne' nonzero
  rw [coneLift, dite_eq_left member]
  congr 1
  apply Subtype.ext
  simp only [homeomorphUnitSphereProd_apply_fst_coe, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, CollisionNormal.norm_coe, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem native_polar_preserving
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    MeasurePreserving
      (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
        p.2.1 • (p.1 : E))
      (((volume : Measure E).toSphere).prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))
      (volume : Measure E) := by
  let e := homeomorphUnitSphereProd E
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hi := MeasurePreserving.symm e.toMeasurableEquiv hp
  have hc : MeasurePreserving
      (Subtype.val : ({0}ᶜ : Set E) → E)
      ((volume : Measure E).comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl]
    simp
  simpa only [e, Function.comp_def,
    Homeomorph.toMeasurableEquiv_symm_coe,
    homeomorphUnitSphereProd_symm_apply_coe] using hc.comp hi

private theorem sphere_integral_eq_dimension_mul_cone {d : ℕ}
    (hd : 0 < d) {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ omega, H omega ∂collisionSphereMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ x : Velocity d,
        (Metric.ball 0 1).indicator (coneLift H) x := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let G : Velocity d → ℝ≥0∞ := (Metric.ball 0 1).indicator (coneLift H)
  have hG : Measurable G := (measurable_coneLift hH).indicator measurableSet_ball
  have hp : MeasurePreserving
      (fun p : CollisionNormal d × Ioi (0 : ℝ) =>
        p.2.1 • (p.1 : Velocity d))
      ((collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1)))
      (volume : Measure (Velocity d)) := by
    simpa only [collisionSphereMeasure, finrank_euclideanSpace_fin] using
      native_polar_preserving (Velocity d)
  have radial (omega : CollisionNormal d) :
      (∫⁻ r : Ioi (0 : ℝ), G (r.1 • (omega : Velocity d))
        ∂Measure.volumeIoiPow (d - 1)) = H omega * (d : ℝ≥0∞)⁻¹ := by
    have onePositive : (0 : ℝ) < 1 := by norm_num
    have cutoff : (fun r : Ioi (0 : ℝ) => G (r.1 • (omega : Velocity d))) =
        (Iio (⟨(1 : ℝ), onePositive⟩ : Ioi (0 : ℝ))).indicator (fun _ => H omega) := by
      funext r
      have hr : (0 : ℝ) < r.1 := r.2
      have member : r.1 • (omega : Velocity d) ∈ Metric.ball 0 1 ↔ r.1 < 1 := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr, CollisionNormal.norm_coe, mul_one]
      by_cases small : r.1 < 1
      · rw [show G (r.1 • (omega : Velocity d)) =
            coneLift H (r.1 • (omega : Velocity d)) from
          Set.indicator_of_mem (member.mpr small) (coneLift H),
          coneLift_positive_smul H omega hr,
          Set.indicator_of_mem (show r ∈ Iio (⟨(1 : ℝ), onePositive⟩ : Ioi (0 : ℝ)) from small)]
      · rw [show G (r.1 • (omega : Velocity d)) = 0 from
          Set.indicator_of_notMem (fun h => small (member.mp h)) (coneLift H),
          Set.indicator_of_notMem
            (show r ∉ Iio (⟨(1 : ℝ), onePositive⟩ : Ioi (0 : ℝ)) from small)]
    rw [cutoff, lintegral_indicator_const measurableSet_Iio,
      Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel (by omega : 1 ≤ d), one_pow]
    have positive : 0 < (d : ℝ) := by exact_mod_cast hd
    have castDimension : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    rw [castDimension, ENNReal.ofReal_div_of_pos positive, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div]
  have cone : (∫⁻ x : Velocity d, G x) =
      (∫⁻ omega, H omega ∂collisionSphereMeasure d) * (d : ℝ≥0∞)⁻¹ := by
    rw [← hp.lintegral_comp hG]
    refine (lintegral_prod _ (hG.comp hp.measurable).aemeasurable).trans ?_
    calc
      _ = ∫⁻ omega, H omega * (d : ℝ≥0∞)⁻¹ ∂collisionSphereMeasure d :=
        lintegral_congr radial
      _ = _ := lintegral_mul_const _ hH
  change (∫⁻ omega, H omega ∂collisionSphereMeasure d) = (d : ℝ≥0∞) * ∫⁻ x, G x
  rw [cone, mul_comm _ ((d : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hd.ne') (by simp), one_mul]

private theorem finrank_perpendicular {d : ℕ} (n : CollisionNormal d) :
    Module.finrank ℝ (Submodule.span ℝ {(n : Velocity d)})ᗮ = d - 1 := by
  have nonzero : (n : Velocity d) ≠ 0 := by
    intro equal
    exact zero_ne_one (by simpa only [equal, norm_zero] using CollisionNormal.norm_coe n)
  have dimension := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(n : Velocity d)})
  rw [finrank_span_singleton nonzero, finrank_euclideanSpace_fin] at dimension
  omega

/-- Exact native unit-cone formula in normal/perpendicular polar coordinates.
The arbitrary SAME sphere test survives all maps. The intrinsic sphere
measure and r^(d-2) are retained, including the two-point sphere for d=2.
This is a proved measure prerequisite, not a prescribed-height trace law. -/
theorem lintegral_sphere_eq_normal_perpendicular_polar_cone
    {d : ℕ} (hd : 2 ≤ d) (n : CollisionNormal d)
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ omega, H omega ∂collisionSphereMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ t : ℝ,
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
          ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (d - 2)) *
            (Metric.ball (0 : Velocity d) 1).indicator (coneLift H)
              (t • (n : Velocity d) + r.1 • ((theta :
                (Submodule.span ℝ {(n : Velocity d)})ᗮ) : Velocity d))
            ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
          ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere) := by
  let P := (Submodule.span ℝ {(n : Velocity d)})ᗮ
  have rank : Module.finrank ℝ P = d - 1 := finrank_perpendicular n
  let : Nontrivial P := Module.nontrivial_of_finrank_pos (by rw [rank]; omega)
  let G : Velocity d → ℝ≥0∞ := (Metric.ball 0 1).indicator (coneLift H)
  have hG : Measurable G := (measurable_coneLift hH).indicator measurableSet_ball
  have normal : (∫⁻ x : Velocity d, G x) =
      ∫⁻ t : ℝ, ∫⁻ w : P, G (t • (n : Velocity d) + (w : Velocity d)) := by
    have joint := NativeNormalPerpendicularCoordinates.lintegral_same_joint_test
      (0 : Velocity d) n (H := fun p => G p.1) (hG.comp measurable_fst)
    simpa only [zero_add] using joint
  have hp : MeasurePreserving
      (fun p : Metric.sphere (0 : P) 1 × Ioi (0 : ℝ) => p.2.1 • (p.1 : P))
      (((volume : Measure P).toSphere).prod (Measure.volumeIoiPow (d - 2)))
      (volume : Measure P) := by
    simpa only [rank, Nat.sub_sub] using native_polar_preserving P
  rw [sphere_integral_eq_dimension_mul_cone (by omega : 0 < d) hH, normal]
  congr 1
  apply lintegral_congr
  intro t
  let K : P → ℝ≥0∞ := fun w => G (t • (n : Velocity d) + (w : Velocity d))
  have hK : Measurable K := hG.comp (by fun_prop)
  change (∫⁻ w : P, K w) = _
  rw [← hp.lintegral_comp hK]
  refine (lintegral_prod _ (hK.comp hp.measurable).aemeasurable).trans ?_
  apply lintegral_congr
  intro theta
  change (∫⁻ r : Ioi (0 : ℝ), K (r.1 • (theta : P))
    ∂Measure.volumeIoiPow (d - 2)) = _
  rw [Measure.volumeIoiPow]
  refine (lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop)
    (show Measurable (fun r : Ioi (0 : ℝ) => K (r.1 • (theta : P))) from
      hK.comp (by fun_prop))).trans ?_
  rfl

end

end Boltzmann.HardSphere.NativeSphereHeightCoordinates
