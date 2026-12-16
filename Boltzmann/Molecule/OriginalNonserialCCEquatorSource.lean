module

public import Boltzmann.Molecule.Definition93OriginalNonserialCCJointSurface
public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable
public import Boltzmann.Molecule.NativePartnerEquatorSurface

/-!
# The original nonserial C/C whole source in first-partner equator coordinates


Locked arXiv:2408.07818v3, P9.3(2), Case 3, printed81--82,
(9.41)--(9.45). Apply the proved genuine single-contact equator law
to the first surface in the actual original nonserial two-contact
source. The second contact stays at the literal first bottom SECOND
phase, with its full conditional surface and the SAME complete raw test.

The integrated second-contact profile is measurably derived from its
actual kernel. No source, profile, L1, finite mass, or prescribed-fiber
law is supplied. All original phases, ordered pairs, fixed flags and
both signed clocks remain. The first radius power and inverse radius
are explicit; the second radius power stays in its actual surface.

This whole-source identity is not a disintegration at every physical
fixed boundary, and does not establish the Case 3 Jacobian estimate,
full P9.3/P9.7, Section 6, or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCEquatorSource

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource SlotZeroOutputJoint
open HardSphere.ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact first-partner equator coordinates for the actual original
whole nonserial C/C source, retaining the dependent second contact. -/
theorem lintegral_joint_eq_first_partner_equator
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
    (hd : 2 ≤ d) (omega0 : HardSphere.CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ u : Velocity d, ENNReal.ofReal (‖u‖⁻¹) *
            ∫⁻ theta : Metric.sphere
                (0 : (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ) 1,
              let omega : HardSphere.CollisionNormal d :=
                ⟨((theta : (Submodule.span ℝ
                  {(outputNormal omega0 0 u : Velocity d)})ᗮ) : Velocity d), by
                  simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                    using theta.property⟩
              ∫⁻ a : ℝ, ENNReal.ofReal a *
                let jointF := outputJoint epsilon anchor time omega
                  (anchor.2 + a • (omega : Velocity d) + u)
                  (anchor.2 + a • (omega : Velocity d))
                ∫⁻ parametersG : SurfaceParameters d,
                  T (terminalPairDecoder data wellFormed F G different exhaustive
                    presentations bond bondForm uniqueBond secondBond noEmpty schedule
                    (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG))
                  ∂surfaceParameterMeasure epsilon jointF.2.1.2
              ∂(volume : Measure ℝ)
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ).toSphere)
            ∂(volume : Measure (Velocity d))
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
    noEmpty schedule hCF hCG (by omega : 0 < d) he hT]
  apply lintegral_congr
  intro anchor
  exact NativePartnerEquatorSurface.lintegral_surface_eq_partner_equator hd he anchor omega0 hH

end

end Boltzmann.Molecule.OriginalNonserialCCEquatorSource
