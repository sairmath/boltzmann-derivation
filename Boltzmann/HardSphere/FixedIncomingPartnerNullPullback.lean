module

public import Boltzmann.HardSphere.FixedIncomingOutgoingNullPullback
public import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Two-dimensional fixed-incoming second-outgoing null-set pullback

Source context: the actual hard-sphere velocities in (1.14), and complete
locked Appendix A, printed pages 188--189. In dimension two the orthogonal
complement of a unit normal is the line spanned by its quarter-turn. Thus
the second outgoing map is exactly the already-proved first outgoing map
after rotating the full collision sphere. Sphere rotation invariance is
proved from the actual Haar-to-sphere cone formula and ambient orthogonal
volume preservation, not assumed as a disintegration identity.

The second-outgoing conclusion is restricted to dimension two. Dimension
one has a constant second-outgoing map at every fixed incoming velocity,
so an all-dimensional statement would be false. Higher-dimensional
rotational averaging is not asserted or supplied by this two-dimensional
argument. No velocity-pair AE result is restricted to a fixed fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section

variable {d : ℕ}

/-- An actual orthogonal velocity transformation restricts to the full
unit collision sphere. -/
def collisionNormalMapIsometry
    (R : Boltzmann.Velocity d ≃ₗᵢ[ℝ] Boltzmann.Velocity d)
    (ω : CollisionNormal d) : CollisionNormal d :=
  ⟨R ω, by rw [mem_sphere_zero_iff_norm, R.norm_map]; exact CollisionNormal.norm_coe ω⟩

private theorem measurable_collisionNormalMapIsometry
    (R : Boltzmann.Velocity d ≃ₗᵢ[ℝ] Boltzmann.Velocity d) :
    Measurable (collisionNormalMapIsometry R) :=
  (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem cone_preimage_collisionNormalMapIsometry
    (R : Boltzmann.Velocity d ≃ₗᵢ[ℝ] Boltzmann.Velocity d)
    (s : Set (CollisionNormal d)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (collisionNormalMapIsometry R ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
    exact ⟨r, hr, R ω, ⟨collisionNormalMapIsometry R ω, hω, rfl⟩,
      (R.map_smul r ω).symm⟩
  · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
    refine ⟨r, hr, R.symm ω, ⟨collisionNormalMapIsometry R.symm ω, ?_, rfl⟩, ?_⟩
    · have heq : collisionNormalMapIsometry R (collisionNormalMapIsometry R.symm ω) = ω := by
        apply Subtype.ext
        exact R.apply_symm_apply ω
      change collisionNormalMapIsometry R (collisionNormalMapIsometry R.symm ω) ∈ s
      rwa [heq]
    · apply R.injective
      rw [R.map_smul, R.apply_symm_apply]
      exact hx

/-- Every orthogonal velocity transformation preserves the actual full,
unnormalized collision sphere measure, in every dimension. -/
theorem measurePreserving_collisionNormalMapIsometry
    (R : Boltzmann.Velocity d ≃ₗᵢ[ℝ] Boltzmann.Velocity d) :
    MeasurePreserving (collisionNormalMapIsometry R)
      (collisionSphereMeasure d) (collisionSphereMeasure d) := by
  refine ⟨measurable_collisionNormalMapIsometry R, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_collisionNormalMapIsometry R) hs,
    collisionSphereMeasure, Measure.toSphere_apply' _
      ((measurable_collisionNormalMapIsometry R) hs), Measure.toSphere_apply' _ hs,
    cone_preimage_collisionNormalMapIsometry]
  congr 1
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

instance velocityTwo_finrank : Fact (Module.finrank ℝ (Boltzmann.Velocity 2) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

private def planarQuarterTurn : Boltzmann.Velocity 2 ≃ₗᵢ[ℝ] Boltzmann.Velocity 2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation

private theorem planar_projection_decomposition (u : Boltzmann.Velocity 2)
    (ω : CollisionNormal 2) :
    inner ℝ u (ω : Boltzmann.Velocity 2) • (ω : Boltzmann.Velocity 2) +
      inner ℝ u (planarQuarterTurn ω) • planarQuarterTurn ω = u := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  apply ext_inner_right ℝ
  intro y
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change inner ℝ u (ω : Boltzmann.Velocity 2) * inner ℝ (ω : Boltzmann.Velocity 2) y +
    inner ℝ u (o.rightAngleRotation ω) * inner ℝ (o.rightAngleRotation ω) y = inner ℝ u y
  rw [real_inner_comm (ω : Boltzmann.Velocity 2) u,
    real_inner_comm (o.rightAngleRotation ω) u,
    o.inner_rightAngleRotation_left, o.inner_rightAngleRotation_left]
  simpa only [CollisionNormal.norm_coe, one_pow, one_mul] using
    o.inner_mul_inner_add_areaForm_mul_areaForm (ω : Boltzmann.Velocity 2) u y

private theorem postPartnerVelocity_eq_postVelocity_quarterTurn
    (v v₁ : Boltzmann.Velocity 2) (ω : CollisionNormal 2) :
    postPartnerVelocity v v₁ ω = postVelocity v v₁ (planarQuarterTurn ω) := by
  have hdecomp := planar_projection_decomposition (v₁ - v) ω
  simp only [postPartnerVelocity, postVelocity, collisionCoefficient,
    ← neg_sub v₁ v, inner_neg_left, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  calc
    v₁ - inner ℝ (v₁ - v) (ω : Boltzmann.Velocity 2) • (ω : Boltzmann.Velocity 2) =
        v + ((v₁ - v) - inner ℝ (v₁ - v) (ω : Boltzmann.Velocity 2) •
          (ω : Boltzmann.Velocity 2)) := by abel
    _ = v + inner ℝ (v₁ - v) (planarQuarterTurn ω) • planarQuarterTurn ω := by
      congr 1
      exact (sub_eq_iff_eq_add).mpr (hdecomp.symm.trans (add_comm _ _))

/-- In dimension two, the actual second outgoing map pulls back null sets
at every fixed incoming velocity. The quarter-turn of the full sphere
identifies it exactly with the already-proved first outgoing map. -/
theorem quasiMeasurePreserving_postPartnerVelocity_fixedIncoming_two
    (v : Boltzmann.Velocity 2) :
    MeasureTheory.QuasiMeasurePreserving
      (fun p : Boltzmann.Velocity 2 × CollisionNormal 2 => postPartnerVelocity v p.1 p.2)
      ((volume : Measure (Boltzmann.Velocity 2)).prod (collisionSphereMeasure 2))
      volume := by
  have hrot := MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure (Boltzmann.Velocity 2)))
      (measurePreserving_collisionNormalMapIsometry planarQuarterTurn).quasiMeasurePreserving
  have h := (quasiMeasurePreserving_postVelocity_fixedIncoming v).comp hrot
  have heq : (fun p : Boltzmann.Velocity 2 × CollisionNormal 2 => postPartnerVelocity v p.1 p.2) =
      (fun p : Boltzmann.Velocity 2 × CollisionNormal 2 => postVelocity v p.1 p.2) ∘
        Prod.map id (collisionNormalMapIsometry planarQuarterTurn) := by
    funext p
    exact postPartnerVelocity_eq_postVelocity_quarterTurn v p.1 p.2
  rw [heq]
  exact h

/-- Arbitrary ambient velocity-AE predicates transfer through the actual
second outgoing velocity in dimension two, in partner-then-normal order. -/
theorem ae_ae_postPartnerVelocity_fixedIncoming_two_of_ae
    (v : Boltzmann.Velocity 2) {P : Boltzmann.Velocity 2 → Prop}
    (hP : ∀ᵐ u ∂volume, P u) :
    ∀ᵐ v₁ : Boltzmann.Velocity 2 ∂volume,
      ∀ᵐ ω : CollisionNormal 2 ∂collisionSphereMeasure 2, P (postPartnerVelocity v v₁ ω) :=
  Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_postPartnerVelocity_fixedIncoming_two v).ae hP)

end

end Boltzmann.HardSphere
