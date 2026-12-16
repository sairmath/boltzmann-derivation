module

public import Boltzmann.Molecule.Definition73FixedTopSlotSurface
public import Boltzmann.HardSphere.CollisionNormalReversal

/-!
# Exact original slot-zero readback in native angular coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1,
printed pages 79--80, (9.30)--(9.33). At the actual angular surface
parameter (u, (t, epsilon * omega)), the original clock remains t.
The ordered top pair contains the supplied first anchor and the literal
second phase. Both recovered bottom phases retain their zero-time
position shears. In particular, the actual bottom-first velocity is
postVelocity anchor.velocity u omega, exactly the output variable used
by the native positive-flux change of variables.

The proof unfolds the existing slot orientation and recovered-input
decoder, reusing the proved collision branch swap and normal invariance.
There is no reversal of the clock or velocities, no fixed-flag retagging,
and no contact, source, almost-everywhere or alignment premise. No new
surface measure identity or whole-molecule reconstruction is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SlotZeroAngularReadback

open FixedTopContactSurface FixedTopSlotSurface CollisionJointSurfaceReversal

noncomputable section

/-- The complete actual first-slot surface joint at its native angular
parameters, with both original ordered pairs and the unchanged signed time. -/
theorem slotSurfaceDecoder_zero_angular
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    (u : Velocity d) (time : ℝ) (omega : HardSphere.CollisionNormal d) :
    let partner : PhasePoint d :=
      (epsilon • (omega : Velocity d) - time • (u - anchor.2) + anchor.1, u)
    slotSurfaceDecoder epsilon 0 anchor (u, (time, epsilon • (omega : Velocity d))) =
      (time,
        (((anchor.1 - time • (HardSphere.postVelocity anchor.2 u omega - anchor.2),
            HardSphere.postVelocity anchor.2 u omega),
          (partner.1 - time • (HardSphere.postPartnerVelocity anchor.2 u omega - u),
            HardSphere.postPartnerVelocity anchor.2 u omega)),
         (anchor, partner))) := by
  let partner : PhasePoint d :=
    (epsilon • (omega : Velocity d) - time • (u - anchor.2) + anchor.1, u)
  have normal : epsilon⁻¹ • (epsilon • (omega : Velocity d)) = (omega : Velocity d) := by
    rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
  have firstVelocity : HardSphere.postPartnerVelocity u anchor.2 omega =
      HardSphere.postVelocity anchor.2 u omega :=
    (HardSphere.postPartnerVelocity_neg u anchor.2 omega).symm.trans
      (HardSphere.postPartnerVelocity_swap_neg anchor.2 u omega)
  have secondVelocity : HardSphere.postVelocity u anchor.2 omega =
      HardSphere.postPartnerVelocity anchor.2 u omega :=
    (HardSphere.postVelocity_neg u anchor.2 omega).symm.trans
      (HardSphere.postVelocity_swap_neg anchor.2 u omega)
  have velocities : HardSphere.collisionMap u anchor.2
      (epsilon⁻¹ • (epsilon • (omega : Velocity d))) =
      (HardSphere.postPartnerVelocity anchor.2 u omega,
        HardSphere.postVelocity anchor.2 u omega) := by
    rw [normal, HardSphere.collisionMap]
    exact Prod.ext secondVelocity firstVelocity
  have bottom :
      Prod.swap (recoveredIncoming epsilon (epsilon • (omega : Velocity d))
        time (u, anchor.2) anchor.1) =
      ((anchor.1 - time • (HardSphere.postVelocity anchor.2 u omega - anchor.2),
          HardSphere.postVelocity anchor.2 u omega),
        (partner.1 - time • (HardSphere.postPartnerVelocity anchor.2 u omega - u),
          HardSphere.postPartnerVelocity anchor.2 u omega)) := by
    simp only [recoveredIncoming, reversedSecondPositionShift, velocities]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp only [Prod.swap, surfacePhasePair, partner]
        module
      · rfl
  change (time,
    (Prod.swap (recoveredIncoming epsilon (epsilon • (omega : Velocity d))
      time (u, anchor.2) anchor.1),
     Prod.swap (surfacePhasePair (epsilon • (omega : Velocity d))
      time (u, anchor.2) anchor.1))) = _
  exact Prod.ext rfl (Prod.ext bottom rfl)

/-- The actual decoded first bottom velocity is the SAME post-collision
velocity appearing in the native positive-flux output identity. -/
theorem slotSurfaceDecoder_zero_bottom_first_velocity
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    (u : Velocity d) (time : ℝ) (omega : HardSphere.CollisionNormal d) :
    (slotSurfaceDecoder epsilon 0 anchor
      (u, (time, epsilon • (omega : Velocity d)))).2.1.1.2 =
        HardSphere.postVelocity anchor.2 u omega := by
  exact congrArg (fun joint : ContactJoint d => joint.2.1.1.2)
    (slotSurfaceDecoder_zero_angular he anchor u time omega)

end

end Boltzmann.Molecule.SlotZeroAngularReadback
