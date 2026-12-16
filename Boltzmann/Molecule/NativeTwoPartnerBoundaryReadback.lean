module

public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint

/-!
# Exact boundary readback in successive partner-output coordinates


Locked arXiv:2408.07818v3, P9.3(2), Case 3, printed82,
(9.42)--(9.45). Read the actual bottom-second phase of each complete
outputJoint at the partner-output arguments. The second contact is
anchored at the literal first bottom-second phase. The terminal phase
therefore retains both native normal shifts and both signed-time shears.

The resulting position residual is precisely the paper residual after
replacing each paper separation normal by minus the corresponding
native decoder normal. Both real scalar flux parameters cancel from
the shared and terminal bottom-second phases by the displayed algebra;
they are not erased from the complete joints or their test functions.

These all-point polynomial identities hold even before imposing the
equator orthogonality conditions. They do not infer a conditional law,
Jacobian estimate or unrestricted Delta from a coordinate readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback

open FixedTopContactSurface SlotZeroOutputJoint

noncomputable section

/-- The actual second bottom phase of the complete polynomial joint
at partner-output coordinates; the scalar flux remains in other phases. -/
theorem bottomSecond_outputJoint_partner
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (a : ℝ) (u : Velocity d) :
    (outputJoint epsilon anchor time omega
      (anchor.2 + a • (omega : Velocity d) + u)
      (anchor.2 + a • (omega : Velocity d))).2.1.2 =
      (anchor.1 + epsilon • (omega : Velocity d) - time • u, anchor.2 + u) := by
  dsimp only [outputJoint]
  apply Prod.ext <;> module

/-- Both dependent contacts preserve the literal terminal phase,
including both native normal shifts and signed-time shears. -/
theorem bottomSecond_two_outputJoint_partner
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (timeF timeG : ℝ)
    (omega eta : HardSphere.CollisionNormal d) (a b : ℝ) (u v : Velocity d) :
    let first := outputJoint epsilon anchor timeF omega
      (anchor.2 + a • (omega : Velocity d) + u)
      (anchor.2 + a • (omega : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG eta
      (first.2.1.2.2 + b • (eta : Velocity d) + v)
      (first.2.1.2.2 + b • (eta : Velocity d))
    second.2.1.2 =
      (anchor.1 + epsilon • (omega : Velocity d) - timeF • u +
        epsilon • (eta : Velocity d) - timeG • v,
       anchor.2 + u + v) := by
  dsimp only
  rw [bottomSecond_outputJoint_partner, bottomSecond_outputJoint_partner]

/-- The exact paper shared-position residual, with paper normals equal
to minus the native decoder normals and no clock or fixed end removed. -/
theorem shared_position_residual_two_outputJoint_partner
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (timeF timeG : ℝ)
    (omega eta : HardSphere.CollisionNormal d) (a b : ℝ) (u v : Velocity d) :
    let first := outputJoint epsilon anchor timeF omega
      (anchor.2 + a • (omega : Velocity d) + u)
      (anchor.2 + a • (omega : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG eta
      (first.2.1.2.2 + b • (eta : Velocity d) + v)
      (first.2.1.2.2 + b • (eta : Velocity d))
    (timeG - timeF) • first.2.1.2.2 +
      (anchor.1 + timeF • anchor.2) -
      (second.2.1.2.1 + timeG • second.2.1.2.2) +
      epsilon • ((omega : Velocity d) + (eta : Velocity d)) = 0 := by
  dsimp only [outputJoint]
  module

end

end Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback
