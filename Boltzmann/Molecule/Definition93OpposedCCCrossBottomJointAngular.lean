module

public import Boltzmann.Molecule.Definition93OpposedCCJointSurface
public import Boltzmann.Molecule.Definition73SerialFirstOutputSecondForward
public import Boltzmann.Molecule.Definition73SecondForwardNativeProfileAngular

/-!
# The original opposed C/C joint source in cross-bottom angular coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages
80--81, equations (9.35)--(9.37). The SAME complete original raw-state
test is first transported to the two actual contact surfaces. Native
top-order integration, the actual first-output position shear, and the
genuine whole-pair reversal of the second contact then expose ordinary
native volume at its second bottom phase. Only then is its actual forward
source angularized, with normal -eta and positive incoming flux.

The first original anchor is reconstructed from the actual shared phase
and original signed first time. Both complete joints are passed to the
existing terminal decoder; every original edge, signed clock, presentation,
and fixed flag is retained. Exactly two unnormalized radius factors occur.
All integrals are nonnegative and may be infinite.

This is an unconditioned original-joint identity. No fixed-shape premise,
supplied source law, measurable-profile assumption, prescribed-boundary
conditional law, singular-slice AE transfer, or physical Delta limit is
assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCCrossBottomJointAngular

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource CollisionJointReversal SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual whole original source, with the same raw test and terminal
decoder, equals the native first-output/second-forward angular integral. -/
theorem lintegral_joint_eq_cross_bottom_angular
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ 2 *
        ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
          ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ,
            ∫⁻ eta : HardSphere.CollisionNormal d,
              let jointG := forwardJoint epsilon z7 timeG eta v6
              let shared := jointG.2.2.1
              let anchor : PhasePoint d :=
                (shared.1 + timeF • (shared.2 - velocity), velocity)
              ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
                (ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
                  ∫⁻ w : (Submodule.span ℝ
                      {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
                    T (terminalPairDecoder data wellFormed F G different exhaustive
                      presentations bond bondForm uniqueBond secondBond noEmpty schedule
                      (outputJoint epsilon anchor timeF
                        (outputNormal omega0 velocity shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG)))
              ∂HardSphere.collisionSphereMeasure d := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  have positiveDimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have finiteCoefficient : c ≠ ∞ := ENNReal.ofReal_ne_top
  let P : Velocity d → ℝ → ContactJoint d → ℝ≥0∞ := fun velocity timeF jointG =>
    let shared := jointG.2.2.1
    let anchor : PhasePoint d :=
      (shared.1 + timeF • (shared.2 - velocity), velocity)
    ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon anchor timeF (outputNormal omega0 velocity shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  let angular : Velocity d → ℝ → ℝ≥0∞ := fun velocity timeF =>
    ∫⁻ z7 : PhasePoint d, ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ,
      ∫⁻ eta : HardSphere.CollisionNormal d,
        ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
          P velocity timeF (forwardJoint epsilon z7 timeG eta v6)
        ∂HardSphere.collisionSphereMeasure d
  have extractCoefficient :
      (∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, c * angular velocity timeF) =
        c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, angular velocity timeF := by
    calc
      _ = ∫⁻ velocity : Velocity d, c * ∫⁻ timeF : ℝ, angular velocity timeF := by
        apply lintegral_congr
        intro velocity
        exact lintegral_const_mul' _ _ finiteCoefficient
      _ = _ := lintegral_const_mul' _ _ finiteCoefficient
  calc
    _ = ∫⁻ anchor : PhasePoint d,
        ∫⁻ parametersF : SurfaceParameters d,
          let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
          ∫⁻ parametersG : SurfaceParameters d,
            Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
            ∂surfaceParameterMeasure epsilon jointF.2.1.1
          ∂surfaceParameterMeasure epsilon anchor :=
      OpposedCCJointSurface.lintegral_joint_eq_two_surfaces data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond firstBond secondBond noEmpty
        schedule hCF hCG positiveDimension he hT
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
        ∫⁻ partnerG : PhasePoint d,
          ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
            ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
              Q ((backF.1, (backF.2, (anchor, partnerF))),
                (backG.1, (backG.2, (backF.2.1, partnerG))))
              ∂reverseContactKernel d epsilon (backF.2.1, partnerG)
            ∂reverseContactKernel d epsilon (anchor, partnerF) := by
      apply lintegral_congr
      intro anchor
      exact (SerialTwoContactTopOrder.lintegral_top_order_two_reverse_contacts_eq_surfaces
        positiveDimension he anchor hQ).symm
    _ = c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ,
        ∫⁻ bottomPairG : PhasePoint d × PhasePoint d,
          ∫⁻ outG : ℝ × (PhasePoint d × PhasePoint d),
            P velocity timeF (outG.1, (bottomPairG, outG.2))
            ∂definition73RegularContactKernel d .C (epsilon, bottomPairG) :=
      SerialFirstOutputSecondForward.lintegral_two_reverse_contacts_eq_first_output_second_forward
        hd he omega0 hQ
    _ = c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, c * angular velocity timeF := by
      apply congrArg (fun value : ℝ≥0∞ => c * value)
      apply lintegral_congr
      intro velocity
      apply lintegral_congr
      intro timeF
      exact SecondForwardNativeProfileAngular.lintegral_forward_profile_eq_angular
        positiveDimension he velocity timeF omega0 hQ
    _ = c ^ 2 * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, angular velocity timeF := by
      rw [extractCoefficient, pow_two, mul_assoc]
    _ = _ := rfl

end

end Boltzmann.Molecule.OpposedCCCrossBottomJointAngular
