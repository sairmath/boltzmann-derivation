module

public import Boltzmann.Molecule.Definition93TwoContactAffineTube
public import Boltzmann.Molecule.Definition92ActualAngularPositionReadbacks

/-!
# Actual C angular outputs in the two-contact affine tubes

Locked arXiv:2408.07818v3,
Proposition 9.3(1), equations (9.27)--(9.29), complete printed pages 78--79.

The first contact is derived from the literal angular input and the
existing transported-position identities. The second contact is with the
original seventh phase. The original selected output speed bounds the
resulting radius; no bound on the fixed seventh velocity is assumed.

The actual positive-epsilon C normal is the supplied angular normal, so
the two original outgoing relative velocities are exactly the normal and
perpendicular parts of the incoming relative velocity. Their tube axis
is the literal normalized nonzero vector A, not an independently chosen
direction. Times are arbitrary signed reals, including equal or zero
times. Only A is divided by. These are pointwise implications, with no
volume, source identity, collision indicator, or Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputContactTube

open scoped InnerProductSpace

noncomputable section

private theorem angular_C_relative_velocities
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let q := definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    z₁.2 - q.1.2 =
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) ∧
      z₁.2 - q.2.2 = (z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) := by
  have displacement : z₁.1 -
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
      time • (z₁.2 - v₂) = epsilon • (omega : Velocity d) := by module
  have normal : definition73ContactNormal epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))) =
      (omega : Velocity d) := by
    change epsilon⁻¹ • (z₁.1 -
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
      time • (z₁.2 - v₂)) = (omega : Velocity d)
    rw [displacement, ← mul_smul, inv_mul_cancel₀ he.ne', one_smul]
  dsimp only
  simp only [definition73SerialOutput, normal, HardSphere.postVelocity,
    HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient]
  constructor <;> abel

/-- Any literal non-anchor angular phase satisfies the normalized-axis
affine tube when it has the displayed second contact and original speed
bound. The first contact is proved from its actual angular membership. -/
theorem angular_selected_phase_affine_tube_le
    {d : ℕ} (kind : AtomKind) {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d)
    (member :
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (t₁, (z₁, z₂))
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2)
    (R : ℝ) (speed : ‖phase.2‖ ≤ R)
    (contact₂ : ‖phase.1 - z₇.1 + t₂ • (phase.2 - z₇.2)‖ ≤ epsilon)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let nu : Velocity d := (‖A‖⁻¹ : ℝ) • A
    let b : Velocity d := z₁.2 - z₇.2
    let u : Velocity d := z₁.2 - phase.2
    ‖(u - b) - ⟪u - b, nu⟫_ℝ • nu‖ ≤
      2 * epsilon * (R + ‖z₇.2‖) / ‖A‖ := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let nu : Velocity d := (‖A‖⁻¹ : ℝ) • A
  let b : Velocity d := z₁.2 - z₇.2
  let u : Velocity d := z₁.2 - phase.2
  have transported := ActualAngularPositionReadbacks.serialOutput_angular_transported_positions
    kind epsilon z₁ t₁ omega v₂
  have endpoint : phase.1 + t₁ • phase.2 = z₁.1 + t₁ • z₁.2 ∨
      phase.1 + t₁ • phase.2 =
        z₁.1 + t₁ • z₁.2 - epsilon • (omega : Velocity d) := by
    rcases member with rfl | rfl | rfl
    · exact Or.inr transported.1
    · exact Or.inl transported.2.1
    · exact Or.inr transported.2.2
  have contact₁ : ‖phase.1 - z₁.1 + t₁ • (phase.2 - z₁.2)‖ ≤ epsilon := by
    have error : phase.1 - z₁.1 + t₁ • (phase.2 - z₁.2) =
        (phase.1 + t₁ • phase.2) - (z₁.1 + t₁ • z₁.2) := by module
    rw [error]
    rcases endpoint with first | second
    · rw [first, sub_self, norm_zero]
      exact he.le
    · rw [second, show (z₁.1 + t₁ • z₁.2 - epsilon • (omega : Velocity d)) -
          (z₁.1 + t₁ • z₁.2) = -(epsilon • (omega : Velocity d)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe,
        mul_one, abs_of_pos he]
  have tube := TwoContactAffineTube.relative_velocity_perpendicular_le_of_two_contacts
    z₁.1 phase.1 z₇.1 z₁.2 phase.2 z₇.2 t₁ t₂ epsilon
      contact₁ contact₂ direction_nonzero
  have projection (w : Velocity d) :
      ⟪w, nu⟫_ℝ • nu = (⟪A, w⟫_ℝ / ‖A‖ ^ 2) • A := by
    change ⟪w, (‖A‖⁻¹ : ℝ) • A⟫_ℝ • ((‖A‖⁻¹ : ℝ) • A) = _
    rw [real_inner_smul_right, smul_smul, real_inner_comm w A]
    congr 1
    simp only [div_eq_mul_inv, pow_two]
    ring
  have opposite : (u - b) - ⟪u - b, nu⟫_ℝ • nu =
      -((phase.2 - z₇.2) - (⟪A, phase.2 - z₇.2⟫_ℝ / ‖A‖ ^ 2) • A) := by
    rw [projection]
    have relative : u - b = -(phase.2 - z₇.2) := by
      dsimp only [u, b]
      abel
    rw [relative, inner_neg_right, neg_div, neg_smul]
    module
  have relative_speed : ‖phase.2 - z₇.2‖ ≤ R + ‖z₇.2‖ :=
    (norm_sub_le _ _).trans (add_le_add speed le_rfl)
  change ‖(u - b) - ⟪u - b, nu⟫_ℝ • nu‖ ≤ _
  rw [opposite, norm_neg]
  exact tube.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left relative_speed (by positivity)) (norm_nonneg A))

/-- The literal first C output gives the normal relative-velocity tube.
Neither its first contact nor the exact C velocity formula is assumed. -/
theorem angular_C_first_output_affine_tube_le
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) (R : ℝ)
    (speed :
      let q := definition73SerialOutput .C epsilon
        (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
      ‖q.1.2‖ ≤ R)
    (contact₂ :
      let q := definition73SerialOutput .C epsilon
        (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
      ‖q.1.1 - z₇.1 + t₂ • (q.1.2 - z₇.2)‖ ≤ epsilon)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let nu : Velocity d := (‖A‖⁻¹ : ℝ) • A
    let b : Velocity d := z₁.2 - z₇.2
    let u₃ : Velocity d :=
      ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
    ‖(u₃ - b) - ⟪u₃ - b, nu⟫_ℝ • nu‖ ≤
      2 * epsilon * (R + ‖z₇.2‖) / ‖A‖ := by
  let q := definition73SerialOutput .C epsilon
    (t₁, (z₁,
      (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
  have tube := angular_selected_phase_affine_tube_le .C he z₁ z₇ t₁ t₂ omega v₂
    q.1 (Or.inr (Or.inl rfl)) R speed contact₂ direction_nonzero
  have velocities := angular_C_relative_velocities he z₁ t₁ omega v₂
  dsimp only at tube ⊢
  rw [velocities.1] at tube
  exact tube

/-- The literal second C output gives the perpendicular relative-velocity
tube, with the same original seventh phase and the same signed times. -/
theorem angular_C_second_output_affine_tube_le
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ t₂ : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) (R : ℝ)
    (speed :
      let q := definition73SerialOutput .C epsilon
        (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
      ‖q.2.2‖ ≤ R)
    (contact₂ :
      let q := definition73SerialOutput .C epsilon
        (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
      ‖q.2.1 - z₇.1 + t₂ • (q.2.2 - z₇.2)‖ ≤ epsilon)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let nu : Velocity d := (‖A‖⁻¹ : ℝ) • A
    let b : Velocity d := z₁.2 - z₇.2
    let u₄ : Velocity d := (z₁.2 - v₂) -
      ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
    ‖(u₄ - b) - ⟪u₄ - b, nu⟫_ℝ • nu‖ ≤
      2 * epsilon * (R + ‖z₇.2‖) / ‖A‖ := by
  let q := definition73SerialOutput .C epsilon
    (t₁, (z₁,
      (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
  have tube := angular_selected_phase_affine_tube_le .C he z₁ z₇ t₁ t₂ omega v₂
    q.2 (Or.inr (Or.inr rfl)) R speed contact₂ direction_nonzero
  have velocities := angular_C_relative_velocities he z₁ t₁ omega v₂
  dsimp only at tube ⊢
  rw [velocities.2] at tube
  exact tube

end

end Boltzmann.Molecule.ActualCOutputContactTube
