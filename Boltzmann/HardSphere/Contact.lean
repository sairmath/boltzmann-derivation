module

public import Boltzmann.HardSphere.Collision

/-!
# Contact and pre-collisional geometry

This file records the contact and sign conditions in paper Definition 3.7(2)
and packages equation (1.2) as a jump of two phase points.  The collision
normal is oriented from the second particle to the first, exactly as in the
paper.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

noncomputable section

/-- Two centers are at diameter `ε` with oriented unit normal `ω`, as in
Definition 3.7(2). -/
def ContactAtNormal {d : ℕ} (ε : ℝ) (x x₁ : Boltzmann.Position d)
    (ω : Boltzmann.Velocity d) : Prop :=
  x - x₁ = ε • ω ∧ ‖ω‖ = 1

/-- The pre-collisional contact condition in Definition 3.7(2). -/
def PrecollisionalAtNormal {d : ℕ} (ε : ℝ)
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) : Prop :=
  ContactAtNormal ε (Boltzmann.position z) (Boltzmann.position z₁) ω ∧
    collisionCoefficient (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω ≤ 0

/-- The corresponding outgoing sign condition, used after equation (1.2). -/
def PostcollisionalAtNormal {d : ℕ} (ε : ℝ)
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) : Prop :=
  ContactAtNormal ε (Boltzmann.position z) (Boltzmann.position z₁) ω ∧
    0 ≤ collisionCoefficient (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω

/-- The existential-normal form of the paper's pre-collisional condition. -/
def Precollisional {d : ℕ} (ε : ℝ)
    (z z₁ : Boltzmann.PhasePoint d) : Prop :=
  ∃ ω : Boltzmann.Velocity d, PrecollisionalAtNormal ε z z₁ ω

/-- The existential-normal form of the outgoing sign condition. -/
def Postcollisional {d : ℕ} (ε : ℝ)
    (z z₁ : Boltzmann.PhasePoint d) : Prop :=
  ∃ ω : Boltzmann.Velocity d, PostcollisionalAtNormal ε z z₁ ω

/-- Equation (1.2), including the unchanged positions, as an ordered
two-particle phase-space map. -/
def phaseCollisionMap {d : ℕ} (z z₁ : Boltzmann.PhasePoint d)
    (ω : Boltzmann.Velocity d) :
    Boltzmann.PhasePoint d × Boltzmann.PhasePoint d :=
  ((Boltzmann.position z,
      postVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω),
    (Boltzmann.position z₁,
      postPartnerVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω))

@[simp]
theorem phaseCollisionMap_first_position {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    Boltzmann.position (phaseCollisionMap z z₁ ω).1 = Boltzmann.position z := rfl

@[simp]
theorem phaseCollisionMap_second_position {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    Boltzmann.position (phaseCollisionMap z z₁ ω).2 = Boltzmann.position z₁ := rfl

@[simp]
theorem phaseCollisionMap_first_velocity {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    Boltzmann.velocity (phaseCollisionMap z z₁ ω).1 =
      postVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω := rfl

@[simp]
theorem phaseCollisionMap_second_velocity {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    Boltzmann.velocity (phaseCollisionMap z z₁ ω).2 =
      postPartnerVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω := rfl

/-- Reversing the particle order and the normal preserves contact. -/
theorem contactAtNormal_swap_neg {d : ℕ} {ε : ℝ}
    {x x₁ : Boltzmann.Position d} {ω : Boltzmann.Velocity d}
    (h : ContactAtNormal ε x x₁ ω) :
    ContactAtNormal ε x₁ x (-ω) := by
  constructor
  · calc
      x₁ - x = -(x - x₁) := by abel
      _ = -(ε • ω) := by rw [h.1]
      _ = ε • (-ω) := by simp
  · simpa using h.2

/-- The pre-collisional condition is independent of the ordered naming of
the two particles. -/
theorem precollisionalAtNormal_swap_neg {d : ℕ} {ε : ℝ}
    {z z₁ : Boltzmann.PhasePoint d} {ω : Boltzmann.Velocity d}
    (h : PrecollisionalAtNormal ε z z₁ ω) :
    PrecollisionalAtNormal ε z₁ z (-ω) := by
  refine ⟨contactAtNormal_swap_neg h.1, ?_⟩
  rw [collisionCoefficient_swap_neg]
  exact h.2

/-- The post-collisional condition is independent of the ordered naming of
the two particles. -/
theorem postcollisionalAtNormal_swap_neg {d : ℕ} {ε : ℝ}
    {z z₁ : Boltzmann.PhasePoint d} {ω : Boltzmann.Velocity d}
    (h : PostcollisionalAtNormal ε z z₁ ω) :
    PostcollisionalAtNormal ε z₁ z (-ω) := by
  refine ⟨contactAtNormal_swap_neg h.1, ?_⟩
  rw [collisionCoefficient_swap_neg]
  exact h.2

/-- Swapping the particles and reversing the oriented normal swaps the two
outputs of the phase-space collision map. -/
theorem phaseCollisionMap_swap_neg {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d) :
    phaseCollisionMap z₁ z (-ω) =
      ((phaseCollisionMap z z₁ ω).2, (phaseCollisionMap z z₁ ω).1) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact postVelocity_swap_neg _ _ _
  · apply Prod.ext
    · rfl
    · exact postPartnerVelocity_swap_neg _ _ _

/-- The vector contact relation implies the paper's scalar distance relation. -/
theorem contactAtNormal_dist {d : ℕ} {ε : ℝ}
    {x x₁ : Boltzmann.Position d} {ω : Boltzmann.Velocity d}
    (hε : 0 ≤ ε) (h : ContactAtNormal ε x x₁ ω) :
    dist x x₁ = ε := by
  rw [dist_eq_norm, h.1, norm_smul, h.2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hε]

/-- For positive diameter, the scalar contact equation printed in Definition
1.1 is equivalent to the existence of an oriented unit collision normal.
The reverse implication uses the canonical normal `ε⁻¹ • (x - x₁)`. -/
theorem exists_contactAtNormal_iff_dist_eq {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (x x₁ : Boltzmann.Position d) :
    (∃ ω : Boltzmann.Velocity d, ContactAtNormal ε x x₁ ω) ↔
      dist x x₁ = ε := by
  constructor
  · rintro ⟨ω, hcontact⟩
    exact contactAtNormal_dist hε.le hcontact
  · intro hdist
    let ω : Boltzmann.Velocity d := ε⁻¹ • (x - x₁)
    refine ⟨ω, ?_, ?_⟩
    · dsimp [ω]
      rw [smul_smul, mul_inv_cancel₀ hε.ne']
      simp
    · dsimp [ω]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
        ← dist_eq_norm, hdist, inv_mul_cancel₀ hε.ne']

/-- A collision jump reverses the sign in the pre-collisional condition. -/
theorem phaseCollisionMap_isPostcollisional {d : ℕ} {ε : ℝ}
    {z z₁ : Boltzmann.PhasePoint d} {ω : Boltzmann.Velocity d}
    (h : PrecollisionalAtNormal ε z z₁ ω) :
    PostcollisionalAtNormal ε (phaseCollisionMap z z₁ ω).1
      (phaseCollisionMap z z₁ ω).2 ω := by
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · rw [phaseCollisionMap_first_velocity, phaseCollisionMap_second_velocity,
      collisionCoefficient_post _ _ _ h.1.2]
    exact neg_nonneg.mpr h.2

/-- Equation (1.2) is involutive when the same oriented unit normal is used
for the reverse velocity update. -/
theorem phaseCollisionMap_twice {d : ℕ}
    (z z₁ : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) :
    phaseCollisionMap (phaseCollisionMap z z₁ ω).1
      (phaseCollisionMap z z₁ ω).2 ω = (z, z₁) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change postVelocity
        (postVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω)
        (postPartnerVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω) ω =
          Boltzmann.velocity z
      simpa using
        postVelocity_twice (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω hω
  · apply Prod.ext
    · rfl
    · change postPartnerVelocity
        (postVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω)
        (postPartnerVelocity (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω) ω =
          Boltzmann.velocity z₁
      simpa using
        postPartnerVelocity_twice (Boltzmann.velocity z) (Boltzmann.velocity z₁) ω hω

/-- For a fixed normal, the phase-space collision jump is continuous in the
two incoming phase points. -/
theorem continuous_phaseCollisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) :
    Continuous (fun p : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d =>
      phaseCollisionMap p.1 p.2 ω) := by
  unfold phaseCollisionMap Boltzmann.position Boltzmann.velocity postVelocity
    postPartnerVelocity collisionCoefficient
  fun_prop

/-- For a fixed normal, the phase-space collision jump is Borel measurable. -/
theorem measurable_phaseCollisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d =>
      phaseCollisionMap p.1 p.2 ω) :=
  (continuous_phaseCollisionMap_fixedNormal ω).measurable

end

end Boltzmann.HardSphere
