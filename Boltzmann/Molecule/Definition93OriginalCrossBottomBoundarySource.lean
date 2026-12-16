module

public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Boltzmann.Molecule.Definition93CrossBottomIncidenceBoundaryPosition
public import Boltzmann.Molecule.Definition93CrossBottomBoundaryClockOrder
public import Boltzmann.Molecule.Definition93OriginalCrossBottomIncidenceSource

/-!
# Original cross-bottom source with native fixed phases outside the clocks


Locked arXiv:2408.07818v3, Proposition9.3(2), Case2, printed80--81,
(9.35)--(9.40). Compose the genuine original normalized regular joint
source with native residual-to-position reflection and native Tonelli.
Both original boundary phases lie outside the original signed clocks.
The SAME complete raw-state test and original terminal decoder remain;
the exact native height sphere, radial density and radius factor remain.
Joint incidence-profile measurability is derived, not a supplied premise.
Equal clocks are discarded only under ordinary real time volume.
This is a whole-source identity, not a physical every-fixed conditional
or unrestricted Delta identification. Original fixed readers are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomBoundarySource

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource OpposedCCCrossBottomResidual
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 800000 in
/-- The complete original normalized C/C source has its native boundary
phase pair outside both signed clocks, with its full raw-state test. -/
theorem normalized_lintegral_joint_eq_native_boundary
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
    let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
      T (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
    let H := fun p : ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × ℝ =>
      let z1 := p.1.1.1
      let z7 := p.1.1.2
      let timeF := p.1.2.1
      let timeG := p.1.2.2
      let alpha := p.2
      let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
      if epsilon < ‖zeta‖ then
        (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
          (ENNReal.ofReal (max alpha 0) *
            (ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ •
                    (epsilon • (eta : Velocity d) - zeta)
                  let jointG := forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma)
                  let shared := jointG.2.2.1
                  (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                    ∫⁻ w : (Submodule.span ℝ
                        {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                      Q (outputJoint epsilon z1 timeF
                        (outputNormal omega0 z1.2 shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, T state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
            H ((pair, (timeF, timeG)), alpha))
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  let H := fun p : ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × ℝ =>
      let z1 := p.1.1.1
      let z7 := p.1.1.2
      let timeF := p.1.2.1
      let timeG := p.1.2.2
      let alpha := p.2
      let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
      if epsilon < ‖zeta‖ then
        (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
          (ENNReal.ofReal (max alpha 0) *
            (ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ •
                    (epsilon • (eta : Velocity d) - zeta)
                  let jointG := forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma)
                  let shared := jointG.2.2.1
                  (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                    ∫⁻ w : (Submodule.span ℝ
                        {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                      Q (outputJoint epsilon z1 timeF
                        (outputNormal omega0 z1.2 shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0
  have hH : Measurable H :=
    CrossBottomIncidenceProfileMeasurable.measurable_boundary_incidence_profile
      epsilon omega0 hQ
  have integrated := hH.lintegral_prod_right' (ν := (volume : Measure ℝ))
  refine (OriginalCrossBottomIncidenceSource.normalized_lintegral_joint_eq_native_incidence
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 hT).trans ?_
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
        ∫⁻ timeG : ℝ, ∫⁻ x1 : Position d, ∫⁻ alpha : ℝ,
          H ((((x1, velocity), z7), (timeF, timeG)), alpha) := by
      apply lintegral_congr
      intro velocity
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro z7
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
      exact CrossBottomIncidenceBoundaryPosition.lintegral_incidence_eq_boundary_position
        epsilon velocity timeF timeG clockDifferent.symm z7 omega0 hQ
    _ = ∫⁻ pair : PhasePoint d × PhasePoint d,
        (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
          H ((pair, (timeF, timeG)), alpha))
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      CrossBottomBoundaryClockOrder.lintegral_velocity_clocks_boundary_position_eq_pair_clocks
        integrated
    _ = _ := rfl

end

end Boltzmann.Molecule.OriginalCrossBottomBoundarySource
