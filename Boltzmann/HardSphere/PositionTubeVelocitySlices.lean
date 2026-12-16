module

public import Boltzmann.HardSphere.TranslatedNormalSlabVolume
public import Boltzmann.HardSphere.PerpendicularVelocityVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual ambient velocity slices of shifted position tubes

Locked arXiv:2408.07818v3, Proposition 9.2,
complete printed pages 75--78, especially the position-tube paragraph
following (9.21). These are fixed nonzero REAL-time volume estimates.

The full tube lies in the ball centered at v1 + time^(-1)*a. The normal
tube lies in a slab centered at -inner(a,omega)/time in relative normal
velocity. The perpendicular tube uses the SAME shifted vector center,
after the genuine orthogonal projection contracts the original tube.
All centers are arbitrary; the integrated velocity ball is retained in
each source set. No bound on either fixed or shifted v1 is introduced.

The denominator is abs time, so negative times are included. Zero time
is explicitly excluded and must be handled separately by the later time
decomposition. Zero radii are allowed. These statements neither bound a
shifted collision flux by h/abs time nor assert a source integral, time
volume estimate, singular-AE transfer, or complete Proposition 9.2 gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PositionTubeVelocitySlices

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem norm_le_div_abs_of_smul_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {time h : ℝ} (ht : time ≠ 0) (x : E) (bound : ‖time • x‖ ≤ h) :
    ‖x‖ ≤ h / |time| := by
  apply (le_div_iff₀ (abs_pos.mpr ht)).mpr
  calc
    ‖x‖ * |time| = |time| * ‖x‖ := mul_comm _ _
    _ = ‖time • x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ h := bound

/-- The full shifted position tube is contained in its genuine translated
velocity ball. Dropping the original velocity cutoff only enlarges volume;
no sign condition on R or h is needed for this inclusion. -/
theorem volume_full_position_tube_le
    {d : ℕ} (v₁ a : Velocity d) (time R h : ℝ) (ht : time ≠ 0) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ‖a + time • (v₁ - v₂)‖ ≤ h} ≤
      volume (Metric.closedBall (0 : Velocity d) (h / |time|)) := by
  let center := v₁ + time⁻¹ • a
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ‖a + time • (v₁ - v₂)‖ ≤ h} ⊆
        Metric.closedBall center (h / |time|) := by
    intro v₂ member
    have factor : time • (center - v₂) = a + time • (v₁ - v₂) := by
      dsimp only [center]
      rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, smul_sub]
      abel
    have scaled : ‖time • (center - v₂)‖ ≤ h := by
      rw [factor]
      exact member.2
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact norm_le_div_abs_of_smul_norm_le ht (center - v₂) scaled
  exact (measure_mono contained).trans_eq
    (Measure.addHaar_closedBall_center (volume : Measure (Velocity d)) center (h / |time|))

/-- Projecting a normal position tube onto its actual unit normal gives
the translated scalar slab, uniformly in the external vector a. The slab
center is not zero and does not control the collision flux by its width. -/
theorem volume_normal_position_tube_le
    {d : ℕ} (hd : 0 < d) (omega : CollisionNormal d) (v₁ a : Velocity d)
    (time R h : ℝ) (ht : time ≠ 0) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖a + time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h} ≤
      ENNReal.ofReal (2 * (h / |time|)) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
  let alpha := -(⟪a, (omega : Velocity d)⟫_ℝ / time)
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖a + time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h} ⊆
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha| ≤ h / |time|} := by
    intro v₂ member
    refine ⟨member.1, ?_⟩
    have projected :
        |⟪a + time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d)), (omega : Velocity d)⟫_ℝ| ≤ h := by
      have contraction := abs_real_inner_le_norm
        (a + time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)))
        (omega : Velocity d)
      rw [CollisionNormal.norm_coe, mul_one] at contraction
      exact contraction.trans member.2
    have factor : time * (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha) =
        ⟪a + time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d)), (omega : Velocity d)⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, CollisionNormal.norm_coe, one_pow, mul_one]
      dsimp only [alpha]
      field_simp [ht]
      ring
    apply (le_div_iff₀ (abs_pos.mpr ht)).mpr
    calc
      _ = |time * (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha)| := by
        rw [abs_mul, mul_comm]
      _ ≤ h := by rw [factor]; exact projected
  exact (measure_mono contained).trans
    (TranslatedNormalSlabVolume.volume_shifted_normal_velocity_le
      hd omega v₁ alpha R (h / |time|) hR (div_nonneg hh (abs_nonneg _)))

/-- Orthogonal projection of the perpendicular position tube gives the
existing perpendicular cylinder at v1 + time^(-1)*a. Its original velocity
cutoff and precise d-1 transverse powers are retained, including d=1. -/
theorem volume_perpendicular_position_tube_le
    {d : ℕ} (hd : 0 < d) (omega : CollisionNormal d) (v₁ a : Velocity d)
    (time R h : ℝ) (ht : time ≠ 0) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖a + time • ((v₁ - v₂) -
        ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h} ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * (h / |time|)) ^ (d - 1) := by
  let K : Submodule ℝ (Velocity d) := Submodule.span ℝ {(omega : Velocity d)}
  let P : Velocity d →L[ℝ] Velocity d := Kᗮ.starProjection
  let center := v₁ + time⁻¹ • a
  have formula (u : Velocity d) :
      P u = u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) := by
    change Kᗮ.starProjection u = _
    rw [Submodule.starProjection_orthogonal_val]
    change u - (Submodule.span ℝ {(omega : Velocity d)}).starProjection u = _
    rw [Submodule.starProjection_unit_singleton ℝ (CollisionNormal.norm_coe omega),
      real_inner_comm u (omega : Velocity d)]
  have idempotent (u : Velocity d) : P (P u) = P u := by
    exact (Submodule.starProjection_eq_self_iff (K := Kᗮ)).mpr
      (Submodule.starProjection_apply_mem (Kᗮ) u)
  have contraction (u : Velocity d) : ‖P u‖ ≤ ‖u‖ :=
    (Kᗮ).norm_starProjection_apply_le u
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖a + time • ((v₁ - v₂) -
          ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h} ⊆
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖(center - v₂) -
          ⟪center - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ h / |time|} := by
    intro v₂ member
    refine ⟨member.1, ?_⟩
    have tube : ‖a + time • P (v₁ - v₂)‖ ≤ h := by
      rw [formula]
      exact member.2
    have factor : time • P (center - v₂) = P (a + time • P (v₁ - v₂)) := by
      calc
        _ = time • P ((v₁ - v₂) + time⁻¹ • a) := by
          exact congrArg (fun v : Velocity d => time • P v) (by
            dsimp only [center]
            abel)
        _ = time • (P (v₁ - v₂) + time⁻¹ • P a) := by rw [map_add, map_smul]
        _ = P a + time • P (v₁ - v₂) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
          abel
        _ = _ := by rw [map_add, map_smul, idempotent]
    have scaled : ‖time • P (center - v₂)‖ ≤ h := by
      rw [factor]
      exact (contraction _).trans tube
    rw [← formula]
    exact norm_le_div_abs_of_smul_norm_le ht (P (center - v₂)) scaled
  exact (measure_mono contained).trans
    (PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega center R (h / |time|) hR (div_nonneg hh (abs_nonneg _)))

end

end Boltzmann.HardSphere.PositionTubeVelocitySlices
