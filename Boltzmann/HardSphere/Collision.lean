module

public import Boltzmann.Basic.PhaseSpace

/-!
# Hard-sphere collision convention

This file encodes the post-collisional velocities in paper equation (1.14).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

noncomputable section

/-- The normal component of relative velocity in equation (1.14). -/
def collisionCoefficient {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : ℝ :=
  ⟪v - v₁, ω⟫_ℝ

/-- The first post-collisional velocity in equation (1.14). -/
def postVelocity {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  v - collisionCoefficient v v₁ ω • ω

/-- The second post-collisional velocity in equation (1.14). -/
def postPartnerVelocity {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  v₁ + collisionCoefficient v v₁ ω • ω

/-- The ordered velocity-pair collision map from equation (1.14). -/
def collisionMap {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    Boltzmann.Velocity d × Boltzmann.Velocity d :=
  (postVelocity v v₁ ω, postPartnerVelocity v v₁ ω)

/-- The collision coefficient is jointly continuous in both velocities and
the normal. -/
theorem continuous_collisionCoefficient {d : ℕ} :
    Continuous (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × Boltzmann.Velocity d =>
        collisionCoefficient p.1.1 p.1.2 p.2) := by
  unfold collisionCoefficient
  fun_prop

/-- Equation (1.14) is jointly continuous in both velocities and the normal. -/
theorem continuous_collisionMap {d : ℕ} :
    Continuous (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × Boltzmann.Velocity d =>
        collisionMap p.1.1 p.1.2 p.2) := by
  unfold collisionMap postVelocity postPartnerVelocity collisionCoefficient
  fun_prop

/-- Equation (1.14) is jointly Borel measurable in both velocities and the
normal. -/
theorem measurable_collisionMap {d : ℕ} :
    Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × Boltzmann.Velocity d =>
        collisionMap p.1.1 p.1.2 p.2) :=
  continuous_collisionMap.measurable

/-- For a fixed collision normal, equation (1.14) is continuous in both velocities. -/
theorem continuous_collisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) :
    Continuous (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
      collisionMap p.1 p.2 ω) := by
  unfold collisionMap postVelocity postPartnerVelocity collisionCoefficient
  fun_prop

/-- For a fixed collision normal, equation (1.14) is Borel measurable. -/
theorem measurable_collisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
      collisionMap p.1 p.2 ω) :=
  (continuous_collisionMap_fixedNormal ω).measurable

/-- Equation (1.14) conserves total momentum for every normal vector. -/
theorem postCollision_momentum {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    postVelocity v v₁ ω + postPartnerVelocity v v₁ ω = v + v₁ := by
  simp only [postVelocity, postPartnerVelocity]
  abel

/-- Equation (1.14) conserves kinetic energy when `ω` is a unit vector. -/
theorem postCollision_energy {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    ‖postVelocity v v₁ ω‖ ^ 2 + ‖postPartnerVelocity v v₁ ω‖ ^ 2 =
      ‖v‖ ^ 2 + ‖v₁‖ ^ 2 := by
  simp only [postVelocity, postPartnerVelocity]
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_right, norm_smul, hω, mul_one, Real.norm_eq_abs,
    sq_abs, collisionCoefficient, inner_sub_left]
  ring

/-- For a unit normal, the collision reverses the normal relative velocity. -/
theorem collisionCoefficient_post {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    collisionCoefficient (postVelocity v v₁ ω)
        (postPartnerVelocity v v₁ ω) ω = -collisionCoefficient v v₁ ω := by
  have hinner : ⟪ω, ω⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hω]
    norm_num
  simp only [collisionCoefficient, postVelocity, postPartnerVelocity,
    inner_sub_left, inner_add_left, real_inner_smul_left, hinner]
  ring

/-- Swapping particles and reversing the normal preserves the collision scalar. -/
theorem collisionCoefficient_swap_neg {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    collisionCoefficient v₁ v (-ω) = collisionCoefficient v v₁ ω := by
  simp only [collisionCoefficient, inner_neg_right, inner_sub_left]
  ring

/-- Swapping particles and reversing the normal swaps the first outgoing velocity. -/
theorem postVelocity_swap_neg {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    postVelocity v₁ v (-ω) = postPartnerVelocity v v₁ ω := by
  rw [postVelocity, collisionCoefficient_swap_neg]
  simp only [smul_neg, sub_neg_eq_add]
  rfl

/-- Swapping particles and reversing the normal swaps the second outgoing velocity. -/
theorem postPartnerVelocity_swap_neg {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    postPartnerVelocity v₁ v (-ω) = postVelocity v v₁ ω := by
  rw [postPartnerVelocity, collisionCoefficient_swap_neg]
  simp only [smul_neg]
  rfl

/-- Applying equation (1.14) twice recovers the first incoming velocity. -/
theorem postVelocity_twice {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    postVelocity (postVelocity v v₁ ω) (postPartnerVelocity v v₁ ω) ω = v := by
  rw [postVelocity, collisionCoefficient_post v v₁ ω hω]
  simp only [postVelocity, neg_smul]
  abel

/-- Applying equation (1.14) twice recovers the second incoming velocity. -/
theorem postPartnerVelocity_twice {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    postPartnerVelocity (postVelocity v v₁ ω)
        (postPartnerVelocity v v₁ ω) ω = v₁ := by
  rw [postPartnerVelocity, collisionCoefficient_post v v₁ ω hω]
  simp only [postPartnerVelocity, neg_smul]
  abel

/-- The velocity-pair collision map is an involution for a unit normal. -/
theorem collisionMap_twice {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    collisionMap (collisionMap v v₁ ω).1 (collisionMap v v₁ ω).2 ω = (v, v₁) := by
  apply Prod.ext
  · simpa [collisionMap] using postVelocity_twice v v₁ ω hω
  · simpa [collisionMap] using postPartnerVelocity_twice v v₁ ω hω

@[simp] theorem collisionMap_fst {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    (collisionMap v v₁ ω).1 = postVelocity v v₁ ω := rfl

@[simp] theorem collisionMap_snd {d : ℕ}
    (v v₁ ω : Boltzmann.Velocity d) :
    (collisionMap v v₁ ω).2 = postPartnerVelocity v v₁ ω := rfl

end

end Boltzmann.HardSphere
