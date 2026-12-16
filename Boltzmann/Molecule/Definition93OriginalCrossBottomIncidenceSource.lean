module

public import Boltzmann.Molecule.Definition93SecondForwardNativeProfileIncidence
public import Boltzmann.Molecule.Definition93CrossBottomNativeClockOrder
public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomNormalizedSource
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The original normalized C/C source in native incidence coordinates


Locked arXiv:2408.07818v3, P9.3(2), Case2, (9.35)--(9.40), printed80--81.
The genuine original scheduled regular joint source is composed with the
derived native clock ordering and exact incidence law. The original full
raw test and terminal decoder retain every edge and both signed clocks.
Exactly one original radius factor remains. Equal clocks are removed only
under ordinary real time volume, using null singletons. No source identity,
profile measurability, conditional law or finite-test premise is supplied.
This whole-source identity does not itself identify every prescribed
physical fixed-boundary integral or the unrestricted Delta convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomIncidenceSource

open MeasureTheory Set FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource OpposedCCCrossBottomResidual
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 800000 in
/-- The SAME complete original raw-state test is integrated against the
actual native incidence measure with the original mixed-fixed normalization. -/
theorem normalized_lintegral_joint_eq_native_incidence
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
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    let profile : Velocity d → ℝ → Position d → ContactJoint d → ℝ≥0∞ :=
      fun velocity timeF position jointG =>
        let shared := jointG.2.2.1
        ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ w : (Submodule.span ℝ
              {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
            T (terminalPairDecoder data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty schedule
              (outputJoint epsilon (position, velocity) timeF
                (outputNormal omega0 velocity shared.2)
                (shared.2 + (w : Velocity d)) shared.2, jointG))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, T state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
          ∫⁻ timeG : ℝ, (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
            ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
              ∫⁻ zeta : Velocity d in {zeta | epsilon < ‖zeta‖},
                ENNReal.ofReal (‖zeta‖⁻¹) *
                  ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                    ∫⁻ theta : Metric.sphere
                        (0 : (Submodule.span ℝ
                          {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                      let eta := heightChart (outputNormal omega0 0 zeta)
                        (epsilon / ‖zeta‖) theta
                      let sigma := (timeF - timeG)⁻¹ •
                        (epsilon • (eta : Velocity d) - zeta)
                      profile velocity timeF (z7.1 + timeF • (z7.2 - velocity) - zeta)
                        (forwardJoint epsilon z7 timeG eta
                          (z7.2 + alpha • (eta : Velocity d) + sigma))
                      ∂((volume : Measure (Submodule.span ℝ
                        {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere) := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  refine (OpposedCCCrossBottomNormalizedSource.normalized_lintegral_joint_eq_cross_bottom_angular
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hT).trans ?_
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro velocity
  apply lintegral_congr
  intro timeF
  apply lintegral_congr
  intro z7
  refine (CrossBottomNativeClockOrder.lintegral_velocity_clock_eq_clock_velocity
    epsilon velocity timeF z7 omega0 hQ).trans ?_
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
  exact SecondForwardNativeProfileIncidence.lintegral_angular_profile_eq_incidence
    hd he velocity timeF timeG clockDifferent.symm z7 omega0 hQ

end

end Boltzmann.Molecule.OriginalCrossBottomIncidenceSource
