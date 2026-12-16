module

public import Boltzmann.HardSphere.Collision
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Actual partner-collision differential on normal tangents

Source context: the actual map (1.14) and the fixed-incoming null-set
boundary in complete locked Appendix A, printed pages 188--189. Normal
variations lie in the genuine Euclidean sphere tangent `(ℝ ∙ ω)ᗮ`.
The ambient derivative of the actual second outgoing map is computed,
and its restriction to these normal variations is identified explicitly.

Away from zero tangential outgoing displacement, the restricted linear
map is genuinely surjective by an explicit preimage construction. This
is an algebraic differential result, not an assumed coarea formula,
manifold-chart normal form, or null-set pullback. Mathlib's submersion
API does not presently provide the finite-dimensional converse from
surjective differential, and no measure-theoretic conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped InnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The actual partner-collision linearization, restricted to orthogonal
normal variations. The relative incoming velocity is `u = v₁ - v`. -/
def partnerCollisionDifferential (u ω : Boltzmann.Velocity d) :
    (Boltzmann.Velocity d × (Submodule.span ℝ {ω})ᗮ) →L[ℝ] Boltzmann.Velocity d :=
  let U := ContinuousLinearMap.fst ℝ (Boltzmann.Velocity d) ((Submodule.span ℝ {ω})ᗮ)
  let N := ((Submodule.span ℝ {ω})ᗮ).subtypeL.comp
    (ContinuousLinearMap.snd ℝ (Boltzmann.Velocity d) ((Submodule.span ℝ {ω})ᗮ))
  U - ((innerSL ℝ ω).comp U).smulRight ω -
    ((innerSL ℝ u).comp N).smulRight ω - inner ℝ u ω • N

/-- Exact action of the tangent-restricted continuous linear map. -/
theorem partnerCollisionDifferential_apply (u ω δu : Boltzmann.Velocity d)
    (δω : (Submodule.span ℝ {ω})ᗮ) :
    partnerCollisionDifferential u ω (δu, δω) =
      δu - inner ℝ δu ω • ω - inner ℝ u (δω : Boltzmann.Velocity d) • ω -
        inner ℝ u ω • (δω : Boltzmann.Velocity d) := by
  change δu - inner ℝ ω δu • ω - inner ℝ u (δω : Boltzmann.Velocity d) • ω -
    inner ℝ u ω • (δω : Boltzmann.Velocity d) = _
  rw [real_inner_comm δu ω]

/-- The ambient derivative of the actual second outgoing map is the
displayed collision differential, before restricting normal variations. -/
theorem fderiv_postPartnerVelocity_fixedIncoming_apply
    (v v₁ ω δu δω : Boltzmann.Velocity d) :
    fderiv ℝ (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
      postPartnerVelocity v p.1 p.2) (v₁, ω) (δu, δω) =
        δu - inner ℝ δu ω • ω - inner ℝ (v₁ - v) δω • ω -
          inner ℝ (v₁ - v) ω • δω := by
  have hU := hasFDerivAt_fst (𝕜 := ℝ) (p := (v₁, ω))
  have hN := hasFDerivAt_snd (𝕜 := ℝ) (p := (v₁, ω))
  have hrelative := (hasFDerivAt_const v (v₁, ω)).sub hU
  have h := hU.add ((hrelative.inner ℝ hN).smul hN)
  change HasFDerivAt (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
    p.1 + inner ℝ (v - p.1) p.2 • p.2) _ (v₁, ω) at h
  change fderiv ℝ (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
    p.1 + inner ℝ (v - p.1) p.2 • p.2) (v₁, ω) (δu, δω) = _
  rw [h.fderiv]
  change δu + (inner ℝ (v - v₁) ω • δω +
    (inner ℝ (v - v₁) δω + inner ℝ (0 - δu) ω) • ω) = _
  simp only [zero_sub,
    ← neg_sub v₁ v, inner_neg_left, neg_smul, add_smul]
  abel

/-- The tangent differential is exactly the restriction of the derivative
of the actual collision map, not an unrelated rank surrogate. -/
theorem partnerCollisionDifferential_eq_fderiv
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d)
    (δu : Boltzmann.Velocity d)
    (δω : (Submodule.span ℝ {(ω : Boltzmann.Velocity d)})ᗮ) :
    partnerCollisionDifferential (v₁ - v) ω (δu, δω) =
      fderiv ℝ (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
        postPartnerVelocity v p.1 p.2) (v₁, (ω : Boltzmann.Velocity d))
          (δu, (δω : Boltzmann.Velocity d)) := by
  rw [partnerCollisionDifferential_apply, fderiv_postPartnerVelocity_fixedIncoming_apply]

/-- Nonzero tangential relative displacement supplies the missing normal
output direction, while partner variations supply every tangent direction. -/
theorem partnerCollisionDifferential_surjective
    (u : Boltzmann.Velocity d) (ω : CollisionNormal d)
    (hdisplacement : u - inner ℝ u (ω : Boltzmann.Velocity d) • (ω : Boltzmann.Velocity d) ≠ 0) :
    Function.Surjective (partnerCollisionDifferential u ω) := by
  let q : Boltzmann.Velocity d := u - inner ℝ u (ω : Boltzmann.Velocity d) • (ω : Boltzmann.Velocity d)
  have hq : inner ℝ q (ω : Boltzmann.Velocity d) = 0 := by
    simp only [q, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      CollisionNormal.norm_coe, one_pow, mul_one, sub_self]
  have hωq : inner ℝ (ω : Boltzmann.Velocity d) q = 0 := by
    rwa [real_inner_comm q (ω : Boltzmann.Velocity d)]
  have hnorm : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdisplacement)
  have huq : inner ℝ u q = ‖q‖ ^ 2 := by
    have hu : u = q + inner ℝ u (ω : Boltzmann.Velocity d) • (ω : Boltzmann.Velocity d) := by
      dsimp [q]
      abel
    calc
      inner ℝ u q = inner ℝ (q + inner ℝ u (ω : Boltzmann.Velocity d) •
          (ω : Boltzmann.Velocity d)) q := congrArg (fun z => inner ℝ z q) hu
      _ = ‖q‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left, hωq, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
  intro y
  let η : Boltzmann.Velocity d := (-(inner ℝ y (ω : Boltzmann.Velocity d)) / ‖q‖ ^ 2) • q
  have hη : inner ℝ η (ω : Boltzmann.Velocity d) = 0 := by
    dsimp only [η]
    rw [real_inner_smul_left, hq, mul_zero]
  have hηmem : η ∈ (Submodule.span ℝ {(ω : Boltzmann.Velocity d)})ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hη
  have huη : inner ℝ u η = -(inner ℝ y (ω : Boltzmann.Velocity d)) := by
    dsimp only [η]
    rw [inner_smul_right, huq]
    exact div_mul_cancel₀ _ hnorm
  let δu : Boltzmann.Velocity d := y - inner ℝ y (ω : Boltzmann.Velocity d) •
    (ω : Boltzmann.Velocity d) + inner ℝ u (ω : Boltzmann.Velocity d) • η
  have hδu : inner ℝ δu (ω : Boltzmann.Velocity d) = 0 := by
    simp only [δu, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, CollisionNormal.norm_coe, one_pow, mul_one,
      hη, mul_zero, sub_self, add_zero]
  refine ⟨(δu, ⟨η, hηmem⟩), ?_⟩
  rw [partnerCollisionDifferential_apply, hδu, huη, zero_smul, sub_zero]
  dsimp [δu]
  rw [neg_smul]
  abel

end

end Boltzmann.HardSphere
