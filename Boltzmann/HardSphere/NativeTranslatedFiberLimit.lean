module

public import Boltzmann.HardSphere.MeasurableNormalReflection
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The zero-translation limit of the actual native perpendicular fibers


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed page 82.
This is the left-hand compact-test limit needed before an independently
proved equator incidence identity. The SAME continuous compact test keeps
its full dependence on the actual unit normal and the ambient velocity.

The actual volume-preserving perpendicular reflection puts all fibers on
one fixed native carrier. Its joint measurability suffices; continuity of
the normal-dependent reflection is neither asserted nor needed. Compact
support supplies a velocity radius and a global test bound. For shifts of
absolute value at most one, a nonzero test forces the reference vector
into the native ball of radius R+1. The resulting sphere-times-ball
indicator has finite integral, giving genuine dominated convergence.

The limit is two-sided in the real translation parameter, hence also
valid from the positive side. No measurable-profile, finite-integral,
domination, source, equator reciprocity or Jacobian premise is supplied.
The actual unit reference normal is the only dimension requirement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.HardSphere.NativeTranslatedFiberLimit

open MeasureTheory Filter Set
open MeasurableNormalReflection
open scoped ENNReal Topology

noncomputable section

/-- Native perpendicular integration of the SAME compact continuous test
converges to its zero-translation value, retaining the actual normal. -/
theorem tendsto_lintegral_translated_perpendicular
    {d : ℕ} (omega0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ}
    (hF : Continuous F) (compactF : HasCompactSupport F) :
    Tendsto (fun epsilon : ℝ =>
      ∫⁻ eta : CollisionNormal d,
        (∫⁻ w : ↥((Submodule.span ℝ {(eta : Velocity d)})ᗮ),
          ENNReal.ofReal (F (eta, epsilon • (eta : Velocity d) + (w : Velocity d))))
        ∂collisionSphereMeasure d)
      (𝓝 0)
      (𝓝 (∫⁻ eta : CollisionNormal d,
        (∫⁻ w : ↥((Submodule.span ℝ {(eta : Velocity d)})ᗮ),
          ENNReal.ofReal (F (eta, (w : Velocity d))))
        ∂collisionSphereMeasure d)) := by
  let K : Submodule ℝ (Velocity d) := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
  let mu : Measure (CollisionNormal d × K) :=
    (collisionSphereMeasure d).prod (volume : Measure K)
  let H : ℝ → CollisionNormal d × K → ℝ≥0∞ := fun epsilon p =>
    ENNReal.ofReal (F (p.1, epsilon • (p.1 : Velocity d) +
      (perpendicularReflection omega0 p.1 p.2 : Velocity d)))
  have hH (epsilon : ℝ) : Measurable (H epsilon) := by
    have normalMeasurable : Measurable
        (fun p : CollisionNormal d × K => (p.1 : Velocity d)) :=
      measurable_fst.subtype_val
    have scalarMeasurable : Measurable
        (fun _p : CollisionNormal d × K => epsilon) := measurable_const
    have shifted : Measurable (fun p : CollisionNormal d × K =>
        epsilon • (p.1 : Velocity d) +
          (perpendicularReflection omega0 p.1 p.2 : Velocity d)) :=
      (scalarMeasurable.smul normalMeasurable).add
        (measurable_perpendicularReflection omega0)
    exact (hF.measurable.comp (measurable_fst.prodMk shifted)).ennreal_ofReal
  have same (epsilon : ℝ) :
      (∫⁻ p, H epsilon p ∂mu) =
        ∫⁻ eta : CollisionNormal d,
          (∫⁻ w : ↥((Submodule.span ℝ {(eta : Velocity d)})ᗮ),
            ENNReal.ofReal (F (eta, epsilon • (eta : Velocity d) + (w : Velocity d))))
          ∂collisionSphereMeasure d := by
    rw [show mu = (collisionSphereMeasure d).prod (volume : Measure K) from rfl,
      lintegral_prod _ (hH epsilon).aemeasurable]
    apply lintegral_congr
    intro eta
    have sectionMeasurable : Measurable
        (fun w : ↥((Submodule.span ℝ {(eta : Velocity d)})ᗮ) =>
          ENNReal.ofReal (F (eta, epsilon • (eta : Velocity d) + (w : Velocity d)))) :=
      (hF.measurable.comp (measurable_const.prodMk
        (measurable_const.add measurable_subtype_coe))).ennreal_ofReal
    exact (measurePreserving_perpendicularReflection omega0 eta).lintegral_comp
      sectionMeasurable
  obtain ⟨R, _positiveR, radius⟩ :=
    (compactF.isCompact.image continuous_snd).isBounded.exists_pos_norm_le
  obtain ⟨C, bounded⟩ := compactF.exists_bound_of_continuous hF
  let S : Set (CollisionNormal d × K) :=
    Set.univ ×ˢ Metric.closedBall (0 : K) (R + 1)
  have measurableS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_closedBall
  let bound : CollisionNormal d × K → ℝ≥0∞ := S.indicator (fun _ => ENNReal.ofReal C)
  have boundFinite : (∫⁻ p, bound p ∂mu) ≠ ∞ := by
    change (∫⁻ p, S.indicator (fun _ => ENNReal.ofReal C) p ∂mu) ≠ ∞
    rw [lintegral_indicator_const measurableS]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    change (collisionSphereMeasure d).prod (volume : Measure K)
      (Set.univ ×ˢ Metric.closedBall (0 : K) (R + 1)) ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ne_of_lt measure_closedBall_lt_top)
  have supportBound (epsilon : ℝ) (small : |epsilon| ≤ 1)
      (p : CollisionNormal d × K)
      (nonzero : F (p.1, epsilon • (p.1 : Velocity d) +
        (perpendicularReflection omega0 p.1 p.2 : Velocity d)) ≠ 0) :
      ‖p.2‖ ≤ R + 1 := by
    have inRadius : ‖epsilon • (p.1 : Velocity d) +
        (perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ ≤ R :=
      radius _ ⟨_, subset_tsupport F nonzero, rfl⟩
    have normReflection :
        ‖(perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ = ‖p.2‖ :=
      (perpendicularReflection omega0 p.1).norm_map p.2
    calc
      ‖p.2‖ = ‖(perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ :=
        normReflection.symm
      _ = ‖(epsilon • (p.1 : Velocity d) +
          (perpendicularReflection omega0 p.1 p.2 : Velocity d)) -
            epsilon • (p.1 : Velocity d)‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖epsilon • (p.1 : Velocity d) +
          (perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ +
            ‖epsilon • (p.1 : Velocity d)‖ := norm_sub_le _ _
      _ ≤ R + 1 := add_le_add inRadius (by
        simpa only [norm_smul, Real.norm_eq_abs, CollisionNormal.norm_coe, mul_one]
          using small)
  have dominated (epsilon : ℝ) (small : |epsilon| ≤ 1)
      (p : CollisionNormal d × K) : H epsilon p ≤ bound p := by
    by_cases member : p ∈ S
    · change H epsilon p ≤ S.indicator (fun _ => ENNReal.ofReal C) p
      rw [Set.indicator_of_mem member]
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bounded _)
    · have zero : F (p.1, epsilon • (p.1 : Velocity d) +
          (perpendicularReflection omega0 p.1 p.2 : Velocity d)) = 0 := by
        by_contra nonzero
        apply member
        refine ⟨Set.mem_univ _, ?_⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          supportBound epsilon small p nonzero
      have vanish : H epsilon p = 0 := by
        simp only [H, zero, ENNReal.ofReal_zero]
      rw [vanish]
      exact zero_le
  have smallEventually : ∀ᶠ epsilon : ℝ in 𝓝 0, |epsilon| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)]
      with epsilon small
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      using small)
  have pointwise (p : CollisionNormal d × K) :
      Tendsto (fun epsilon : ℝ => H epsilon p) (𝓝 0) (𝓝 (H 0 p)) := by
    have continuousTest : Continuous (fun epsilon : ℝ =>
        F (p.1, epsilon • (p.1 : Velocity d) +
          (perpendicularReflection omega0 p.1 p.2 : Velocity d))) :=
      hF.comp (continuous_const.prodMk
        ((continuous_id.smul continuous_const).add continuous_const))
    exact (ENNReal.continuous_ofReal.comp continuousTest).continuousAt.tendsto
  have limit : Tendsto (fun epsilon : ℝ => ∫⁻ p, H epsilon p ∂mu)
      (𝓝 0) (𝓝 (∫⁻ p, H 0 p ∂mu)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence bound
    · exact Filter.Eventually.of_forall hH
    · filter_upwards [smallEventually] with epsilon small
      exact Filter.Eventually.of_forall (dominated epsilon small)
    · exact boundFinite
    · exact Filter.Eventually.of_forall pointwise
  simpa only [same, zero_smul, zero_add] using limit

end

end Boltzmann.HardSphere.NativeTranslatedFiberLimit
