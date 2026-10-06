module

public import Boltzmann.Molecule.Definition93OriginalNonserialCCJointSurface
public import Boltzmann.Molecule.Definition73NativePartnerOutputSurface
public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable

/-!
# The original nonserial C/C source in actual first-partner output coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed81--82,
(9.41)--(9.43). Apply the native second-output normal/perpendicular
substitution to the first contact in the actual original whole source.
The next contact is anchored at the literal first bottom SECOND phase,
with its complete conditional surface and the SAME full raw test retained.
The integrated profile is genuinely measurable from the actual contact
kernel construction; no profile or source-law hypothesis is inserted.

This retains native volume, the unnormalized sphere, both signed clocks,
every original phase and the explicit first radius power. The second
radius power remains inside its actual surface measure. No fixed flag
is changed and no prescribed-fiber, equator or Jacobian law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCPartnerSource

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource NativePartnerOutputJoint
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Actual whole original source after the first partner-output substitution,
keeping the dependent second contact and complete original raw-state test. -/
theorem lintegral_joint_eq_first_partner_output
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
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ∫⁻ a : ℝ, ENNReal.ofReal a *
              (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
                let jointF := partnerOutputJoint epsilon anchor time omega a w
                ∫⁻ parametersG : SurfaceParameters d,
                  T (terminalPairDecoder data wellFormed F G different exhaustive
                    presentations bond bondForm uniqueBond secondBond noEmpty schedule
                    (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG))
                  ∂surfaceParameterMeasure epsilon jointF.2.1.2)
              ∂(volume : Measure ℝ)
            ∂HardSphere.collisionSphereMeasure d
          ∂(volume : Measure ℝ)
        ∂(volume : Measure (PhasePoint d)) := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  let H : ContactJoint d → ℝ≥0∞ := fun jointF =>
    ∫⁻ parametersG : SurfaceParameters d,
      Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
      ∂surfaceParameterMeasure epsilon jointF.2.1.2
  have hH : Measurable H :=
    ContactSurfaceProfileMeasurable.measurable_surface_profile epsilon 0
      (fun jointF : ContactJoint d => jointF.2.1.2) measurable_snd.fst.snd hQ
  rw [OriginalNonserialCCJointSurface.lintegral_joint_eq_two_surfaces data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    noEmpty schedule hCF hCG hd he hT]
  apply lintegral_congr
  intro anchor
  exact NativePartnerOutputSurface.lintegral_surface_eq_partner_output he anchor hH

end

end Boltzmann.Molecule.OriginalNonserialCCPartnerSource
