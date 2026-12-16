module

public import Boltzmann.Molecule.Definition73LocalVectorDelta

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: actual collision output in reversed surface coordinates

Locked source: arXiv:2408.07818v3, equation (1.14), equation (7.3), and
Remark 7.4(1), printed pages 6 and 64--65. At a genuine radius-epsilon
surface point `r`, the actual normal is `epsilon⁻¹ • r`. Its unit norm
follows from positive epsilon and the actual radius equation.

Apply the fixed-normal collision involution to a velocity pair `(w₁,w₂)`
to obtain the input velocities `v`. The original first input position
`r - t • (v.1 - v.2) + b` gives exactly separation `r` at time `t`.
The actual C serial output then has velocities `(w₁,w₂)` and positions
`(r - t • (w₁ - w₂) + b', b')`, where `b' = b + t • (v.2 - w₂)`.
The actual incoming negative-part flux becomes the opposite-sign flux
of `(w₁-w₂,r)` with the same denominator epsilon.

These are pointwise identities on the actual local phase carriers. They
hold for every real time, every velocity pair, and every dimension for
which the stated radius equation is inhabited. No incoming-sign, chosen
output, phase alignment, or separately supplied unit-normal premise is
used. This file asserts no measure preservation for an input-dependent
normal, outgoing marginal theorem, prefix law, or exceptional-set result.
-/

namespace Boltzmann.Molecule

open scoped ENNReal InnerProductSpace

noncomputable section

private theorem contactNormal_surface_input {d : ℕ} (epsilon : ℝ)
    (r v₁ v₂ b : Velocity d) (t : ℝ) :
    definition73ContactNormal epsilon
      (t, ((r - t • (v₁ - v₂) + b, v₁), (b, v₂))) = epsilon⁻¹ • r := by
  change epsilon⁻¹ • ((r - t • (v₁ - v₂) + b) - b + t • (v₁ - v₂)) =
    epsilon⁻¹ • r
  congr 1
  module

/-- The original C serial update in actual surface coordinates, after
reversing the velocities by the genuine collision involution. The second
outgoing zero-time position is the literal translated coordinate `b'`. -/
theorem definition73SerialOutput_collision_surface_reversal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r w₁ w₂ b : Velocity d) (t : ℝ) (hr : ‖r‖ = epsilon) :
    let omega := epsilon⁻¹ • r
    let v := HardSphere.collisionMap w₁ w₂ omega
    let b' := b + t • (v.2 - w₂)
    definition73SerialOutput .C epsilon
        (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) =
      ((r - t • (w₁ - w₂) + b', w₁), (b', w₂)) := by
  let omega : Velocity d := epsilon⁻¹ • r
  let v := HardSphere.collisionMap w₁ w₂ omega
  let b' := b + t • (v.2 - w₂)
  change definition73SerialOutput .C epsilon
      (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) =
    ((r - t • (w₁ - w₂) + b', w₁), (b', w₂))
  have hnormal : definition73ContactNormal epsilon
      (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) = omega :=
    contactNormal_surface_input epsilon r v.1 v.2 b t
  have hunit : ‖omega‖ = 1 := by
    dsimp only [omega]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, hr,
      inv_mul_cancel₀ he.ne']
  have hfirst : HardSphere.postVelocity v.1 v.2 omega = w₁ :=
    HardSphere.postVelocity_twice w₁ w₂ omega hunit
  have hsecond : HardSphere.postPartnerVelocity v.1 v.2 omega = w₂ :=
    HardSphere.postPartnerVelocity_twice w₁ w₂ omega hunit
  simp only [definition73SerialOutput, hnormal, hfirst, hsecond]
  apply Prod.ext
  · apply Prod.ext
    · dsimp only [b']
      module
    · rfl
  · rfl

/-- The actual incoming flux at the same reversed input is exactly the
opposite-sign surface flux, including its pointwise zero and grazing values.
This is an algebraic identity, not a grazing-nullity assertion. -/
theorem definition73IncomingFlux_collision_surface_reversal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r w₁ w₂ b : Velocity d) (t : ℝ) (hr : ‖r‖ = epsilon) :
    let omega := epsilon⁻¹ • r
    let v := HardSphere.collisionMap w₁ w₂ omega
    definition73IncomingFlux epsilon
        (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) =
      ENNReal.ofReal (-min (-⟪w₁ - w₂, r⟫_ℝ / epsilon) 0) := by
  let omega : Velocity d := epsilon⁻¹ • r
  let v := HardSphere.collisionMap w₁ w₂ omega
  change definition73IncomingFlux epsilon
      (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) =
    ENNReal.ofReal (-min (-⟪w₁ - w₂, r⟫_ℝ / epsilon) 0)
  have hnormal : definition73ContactNormal epsilon
      (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) = omega :=
    contactNormal_surface_input epsilon r v.1 v.2 b t
  have hunit : ‖omega‖ = 1 := by
    dsimp only [omega]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, hr,
      inv_mul_cancel₀ he.ne']
  have hcoefficient : HardSphere.collisionCoefficient v.1 v.2 omega =
      -⟪w₁ - w₂, r⟫_ℝ / epsilon := by
    change HardSphere.collisionCoefficient (HardSphere.postVelocity w₁ w₂ omega)
        (HardSphere.postPartnerVelocity w₁ w₂ omega) omega = _
    rw [HardSphere.collisionCoefficient_post w₁ w₂ omega hunit]
    simp only [HardSphere.collisionCoefficient, omega, inner_smul_right]
    rw [div_eq_mul_inv]
    ring
  simp only [definition73IncomingFlux, hnormal, hcoefficient]

end

end Boltzmann.Molecule
