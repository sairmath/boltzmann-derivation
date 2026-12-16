module

public import Boltzmann.Molecule.Definition93OriginalNonserialCCJointSurface
public import Boltzmann.Molecule.NativeTwoPartnerEquatorSurface

/-!
# The actual original nonserial C/C source after both native equator substitutions


Locked arXiv:2408.07818v3, P9.3(2), Case 3, printed81--82,
(9.41)--(9.45). Compose the original whole scheduled-source identity
with both genuine dependent surface-to-equator laws. The SAME arbitrary
measurable complete raw test is pulled back through the actual original
terminal decoder; every edge, fixed flag, ordered pair and both signed
clocks stay unchanged. The second anchor is the actual first bottom
SECOND phase, not an independent input.

Both native radius coefficients, inverse displacement norms, real
scalar fluxes and unnormalized perpendicular spheres remain explicit.
This is a whole-source equality, not a law on each prescribed physical
fixed boundary. The remaining physical-boundary/Jacobian argument of
Case 3 and unrestricted Delta are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCTwoEquatorSource

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open OpposedCCJointPairSource HardSphere HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Both actual equator substitutions for the original whole nonserial
two-C source, preserving its complete decoded observable and dependence. -/
theorem lintegral_joint_eq_two_partner_equators
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) (omega0 : CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ timeF : ℝ, ∫⁻ uF : Velocity d, ENNReal.ofReal (‖uF‖⁻¹) *
            ∫⁻ thetaF : Metric.sphere
                (0 : (Submodule.span ℝ {(outputNormal omega0 0 uF : Velocity d)})ᗮ) 1,
              (let omegaF : CollisionNormal d :=
                ⟨((thetaF : (Submodule.span ℝ
                  {(outputNormal omega0 0 uF : Velocity d)})ᗮ) : Velocity d), by
                  simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                    using thetaF.property⟩
               ∫⁻ aF : ℝ, ENNReal.ofReal aF *
                 (let jointF := outputJoint epsilon anchor timeF omegaF
                    (anchor.2 + aF • (omegaF : Velocity d) + uF)
                    (anchor.2 + aF • (omegaF : Velocity d))
                  let anchorG := jointF.2.1.2
                  ENNReal.ofReal (epsilon ^ (d - 1)) *
                    ∫⁻ timeG : ℝ, ∫⁻ uG : Velocity d, ENNReal.ofReal (‖uG‖⁻¹) *
                      ∫⁻ thetaG : Metric.sphere
                          (0 : (Submodule.span ℝ
                            {(outputNormal omega0 0 uG : Velocity d)})ᗮ) 1,
                        (let omegaG : CollisionNormal d :=
                          ⟨((thetaG : (Submodule.span ℝ
                            {(outputNormal omega0 0 uG : Velocity d)})ᗮ) : Velocity d), by
                            simpa only [Metric.mem_sphere, dist_zero_right,
                              Submodule.norm_coe] using thetaG.property⟩
                         ∫⁻ aG : ℝ, ENNReal.ofReal aG *
                           T (terminalPairDecoder data wellFormed F G different exhaustive
                             presentations bond bondForm uniqueBond secondBond noEmpty schedule
                             (jointF, outputJoint epsilon anchorG timeG omegaG
                               (anchorG.2 + aG • (omegaG : Velocity d) + uG)
                               (anchorG.2 + aG • (omegaG : Velocity d)))))
                        ∂((volume : Measure
                          (Submodule.span ℝ
                            {(outputNormal omega0 0 uG : Velocity d)})ᗮ).toSphere)))
              ∂((volume : Measure
                (Submodule.span ℝ {(outputNormal omega0 0 uF : Velocity d)})ᗮ).toSphere)
            ∂(volume : Measure (Velocity d))
          ∂(volume : Measure ℝ)
        ∂(volume : Measure (PhasePoint d)) := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  rw [OriginalNonserialCCJointSurface.lintegral_joint_eq_two_surfaces data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    noEmpty schedule hCF hCG (by omega : 0 < d) he hT]
  apply lintegral_congr
  intro anchor
  exact NativeTwoPartnerEquatorSurface.lintegral_two_surfaces_eq_partner_equators
    hd he anchor omega0 hQ

end

end Boltzmann.Molecule.OriginalNonserialCCTwoEquatorSource
