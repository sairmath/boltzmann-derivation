module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Boltzmann.HardSphere.SphereMeasure

/-!
# Literal C angular positions in normal and perpendicular tubes

Locked arXiv:2408.07818v3, the original serial
coordinates (9.1), angular input (9.5), and the position cases following
(9.21) in Proposition 9.2, complete printed pages 75--78.

On the SAME positive-epsilon angular input, the actual contact normal
equals omega. The C top-slot-zero position is exactly x1 plus time times
the normal relative velocity. The top-slot-one position is x1 plus time
times the perpendicular relative velocity, minus epsilon times omega.
Thus external-center proximity in the first case gives a normal tube of
radius rho with no epsilon error; the second gives a perpendicular tube
of radius abs epsilon + rho. Time remains an arbitrary signed real.

The bottom-slot-one full tube is already supplied by the literal input
and the earlier angular drift readback. For O, the complete output equals
the input by the existing serial-output definition and O readback, so
top-slot-one has that same full-tube route; no duplicate theorem is added
here. The excluded O top-slot-zero position does not give a gain.
These are pointwise position identities and implications only, not
volume, flux, source-integral, or complete Proposition 9.2 estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularPositionTubeReadbacks

open scoped InnerProductSpace

noncomputable section

/-- Both original C output positions have their exact angular tube
formulas. The contact normal is derived from the supplied angular input,
not assumed as a collision equation on arbitrary states. -/
theorem serialOutput_C_angular_positions
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    let q := definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    q.1.1 = z₁.1 + time •
      (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) ∧
    q.2.1 = z₁.1 + time • ((z₁.2 - v₂) -
      ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) -
        epsilon • (omega : Velocity d) := by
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
  constructor <;> module

/-- External-center proximity of the two literal C output slots gives,
respectively, the exact normal tube and the epsilon-enlarged perpendicular
tube needed by the existing velocity-slice estimates. -/
theorem serialOutput_C_angular_external_position_tubes
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) (center : Position d) (rho : ℝ) :
    let q := definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    (‖q.1.1 - center‖ ≤ rho →
      ‖(z₁.1 - center) + time •
        (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ rho) ∧
    (‖q.2.1 - center‖ ≤ rho →
      ‖(z₁.1 - center) + time • ((z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤
          |epsilon| + rho) := by
  let q := definition73SerialOutput .C epsilon
    (time, (z₁,
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
  have positions := serialOutput_C_angular_positions he z₁ time omega v₂
  change q.1.1 = z₁.1 + time •
      (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) ∧
    q.2.1 = z₁.1 + time • ((z₁.2 - v₂) -
      ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) -
        epsilon • (omega : Velocity d) at positions
  constructor
  · intro close
    have exact_tube : (z₁.1 - center) + time •
        (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) =
          q.1.1 - center := by
      rw [positions.1]
      module
    rw [exact_tube]
    exact close
  · intro close
    have enlarged_tube : (z₁.1 - center) + time • ((z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) =
          epsilon • (omega : Velocity d) + (q.2.1 - center) := by
      rw [positions.2]
      module
    rw [enlarged_tube]
    calc
      _ ≤ ‖epsilon • (omega : Velocity d)‖ + ‖q.2.1 - center‖ := norm_add_le _ _
      _ = |epsilon| + ‖q.2.1 - center‖ := by
        rw [norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one]
      _ ≤ |epsilon| + rho := add_le_add le_rfl close

end

end Boltzmann.Molecule.ActualAngularPositionTubeReadbacks
