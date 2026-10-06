module

public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint

/-!
# The literal paper first-contact joint after native perpendicular negation



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1,
printed pages 79--80, (9.30)--(9.33). The native first-contact normal
is the negative of the paper's omega. After theta = -xi, the native
partner y + xi is exactly y - theta. The entire original joint has
the printed phases z2, z3, z4, with v2 = y - theta and v4 = v1 - theta.
The position shifts and original signed time are retained literally.

The equality uses the existing collisionNormalNeg, not a new normal
parameterization. It is algebraic for arbitrary epsilon, signed time
and theta; the separate proved native perpendicular negation theorem
provides the measure substitution when theta lies in the proper fiber.
The normalized-difference readback is asserted only off zero output
displacement. No source law, contact, fixed-flag change, global reversal,
measure-preserving premise or singular conditional identity is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PaperFirstOutputJoint

open SlotZeroOutputJoint HardSphere.ActualOutputNormal

noncomputable section

/-- The complete actual output joint equals the literal first-contact
paper coordinates, preserving both ordered pairs and the original clock. -/
theorem outputJoint_first_paper
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (paperOmega : HardSphere.CollisionNormal d) (y theta : Velocity d) :
    let v2 := y - theta
    let v4 := anchor.2 - theta
    let z2 : PhasePoint d :=
      (anchor.1 + time • (anchor.2 - v2) - epsilon • (paperOmega : Velocity d), v2)
    let z3 : PhasePoint d := (anchor.1 + time • (anchor.2 - y), y)
    let z4 : PhasePoint d :=
      (anchor.1 + time • (anchor.2 - v4) - epsilon • (paperOmega : Velocity d), v4)
    outputJoint epsilon anchor time (HardSphere.collisionNormalNeg paperOmega) v2 y =
      (time, ((z3, z4), (anchor, z2))) := by
  dsimp only [outputJoint, HardSphere.collisionNormalNeg]
  refine Prod.ext rfl
    (Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_))
      (Prod.ext rfl (Prod.ext ?_ rfl)))
  · module
  · module
  · abel_nf
  · module

/-- Away from zero displacement, negating the actual native output
normal gives precisely the paper's negative normalized difference. -/
theorem collisionNormalNeg_outputNormal_coe_of_ne
    {d : ℕ} (omega0 : HardSphere.CollisionNormal d) (v y : Velocity d)
    (different : y ≠ v) :
    (HardSphere.collisionNormalNeg (outputNormal omega0 v y) : Velocity d) =
      ‖y - v‖⁻¹ • (v - y) := by
  change -(outputNormal omega0 v y : Velocity d) = _
  rw [outputNormal_coe_of_ne omega0 v y different, ← smul_neg, neg_sub]

end

end Boltzmann.Molecule.PaperFirstOutputJoint
