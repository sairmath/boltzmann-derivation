module

public import Boltzmann.Molecule.Definition73SlotZeroAngularReadback
public import Boltzmann.HardSphere.PerpendicularOutputReadback

/-!
# The complete original slot-zero joint with its output velocity explicit



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1,
printed pages 79--80, (9.30)--(9.33). The concrete joint below retains
the supplied anchor, original signed time, normal and partner velocity.
Its first recovered bottom velocity is an explicit output variable;
the other bottom velocity is determined by actual collision momentum.
Both zero-time position shears and both ordered phase pairs are retained.

The decoder comparison is pointwise algebra. No contact, source law,
almost-everywhere alignment, prescribed-output conditional measure or
finite-test premise is introduced. In particular, pointwise readbacks
at zero output displacement are not assertions about a singular fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SlotZeroOutputJoint

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open HardSphere.ActualOutputNormal

noncomputable section

/-- The literal complete original joint with its first bottom velocity
exposed, while retaining the partner and every original phase position. -/
def outputJoint {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (u y : Velocity d) : ContactJoint d :=
  let partner : PhasePoint d :=
    (epsilon • (omega : Velocity d) - time • (u - anchor.2) + anchor.1, u)
  (time,
    (((anchor.1 - time • (y - anchor.2), y),
      (partner.1 - time • ((anchor.2 + u - y) - u), anchor.2 + u - y)),
     (anchor, partner)))

/-- Joint measurability in the actual anchor, signed time, unit normal,
partner velocity and output velocity follows from the displayed polynomial. -/
theorem measurable_outputJoint {d : ℕ} (epsilon : ℝ) :
    Measurable (fun p : PhasePoint d × ℝ × HardSphere.CollisionNormal d ×
        Velocity d × Velocity d =>
      outputJoint epsilon p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold outputJoint
  fun_prop

/-- The actual angular surface decoder is this SAME full joint at the
actual first post-collision velocity; no coordinate is discarded. -/
theorem slotSurfaceDecoder_zero_eq_outputJoint
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (u : Velocity d) :
    slotSurfaceDecoder epsilon 0 anchor
        (u, (time, epsilon • (omega : Velocity d))) =
      outputJoint epsilon anchor time omega u
        (HardSphere.postVelocity anchor.2 u omega) := by
  have momentum := congrArg
    (fun velocity : Velocity d => velocity - HardSphere.postVelocity anchor.2 u omega)
    (HardSphere.postCollision_momentum anchor.2 u omega)
  have partnerVelocity : HardSphere.postPartnerVelocity anchor.2 u omega =
      anchor.2 + u - HardSphere.postVelocity anchor.2 u omega := by
    simpa only [add_sub_cancel_left] using momentum
  have decoded := SlotZeroAngularReadback.slotSurfaceDecoder_zero_angular
    he anchor u time omega
  simpa only [outputJoint, partnerVelocity] using decoded

/-- Throughout the actual intrinsic perpendicular coordinates, the full
surface decoder is the concrete joint with literal first output y. This
includes zero displacement algebraically, not as a conditional-law claim. -/
theorem slotSurfaceDecoder_zero_perpendicular_eq_outputJoint
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    (time : ℝ) (omega0 : HardSphere.CollisionNormal d) (y : Velocity d)
    (w : (Submodule.span ℝ {(outputNormal omega0 anchor.2 y : Velocity d)})ᗮ) :
    slotSurfaceDecoder epsilon 0 anchor
        (y + (w : Velocity d),
          (time, epsilon • (outputNormal omega0 anchor.2 y : Velocity d))) =
      outputJoint epsilon anchor time (outputNormal omega0 anchor.2 y)
        (y + (w : Velocity d)) y := by
  have decoded := slotSurfaceDecoder_zero_eq_outputJoint he anchor time
    (outputNormal omega0 anchor.2 y) (y + (w : Velocity d))
  have outgoing := HardSphere.PerpendicularOutputReadback.postVelocity_perpendicular_output
    omega0 anchor.2 y w
  exact decoded.trans (congrArg (fun velocity : Velocity d =>
    outputJoint epsilon anchor time (outputNormal omega0 anchor.2 y)
      (y + (w : Velocity d)) velocity) outgoing)

end

end Boltzmann.Molecule.SlotZeroOutputJoint
