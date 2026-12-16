module

public import Boltzmann.Molecule.Definition93OriginalNonserialCCJointPairSource
public import Boltzmann.Molecule.Definition73NonserialTwoContactSurfaceOrder

/-!
# The whole original nonserial C/C source on two dependent contact surfaces


Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65,
and Proposition 9.3(2), Case 3, printed pages 81--82, (9.41)--(9.42).
Native original top-triple volume and the two actual reverse C kernels
are first obtained from the whole original scheduled joint source.
Their measurable profile is proved using the actual s-finite kernels.
Two native-product Tonelli identities then put the three top phases in
the order needed by the proved two-contact surface law.

The second surface is anchored at the first actual recovered bottom-second
phase. The SAME arbitrary measurable original raw-state test retains
every original edge, both signed clocks, and all original fixed flags.
No finite-test, L1, contact, alignment, source-law or measurable-profile
premise is added. This is not an every-fixed mixed conditional law,
an angular/output-velocity substitution, or a physical Delta limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointSurface

open MeasureTheory ProbabilityTheory
open OpposedCCJointPairSource CollisionJointReversal
open FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original whole-state joint test equals its native first-anchor
integral over the two genuine dependent C contact surfaces, with no
normalization or replacement of the original complete decoder. -/
theorem lintegral_joint_eq_two_surfaces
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
        ∫⁻ parametersF : SurfaceParameters d,
          let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
          ∫⁻ parametersG : SurfaceParameters d,
            T (terminalPairDecoder data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty schedule
              (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG))
            ∂surfaceParameterMeasure epsilon jointF.2.1.2
          ∂surfaceParameterMeasure epsilon anchor
        ∂(volume : Measure (PhasePoint d)) := by
  let Q : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    T (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule joints)
  have hQ : Measurable Q := hT.comp
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule)
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d)))
    infer_instance
  let secondKernel :
      Kernel ((PhasePoint d × (PhasePoint d × PhasePoint d)) ×
          (ℝ × (PhasePoint d × PhasePoint d)))
        (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun input : (PhasePoint d × (PhasePoint d × PhasePoint d)) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        (input.2.2.2, input.1.2.2)) (by fun_prop)
  have coordinates : Measurable
      (fun input : ((PhasePoint d × (PhasePoint d × PhasePoint d)) ×
          (ℝ × (PhasePoint d × PhasePoint d))) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        ((input.1.2.1, (input.1.2.2, (input.1.1.1, input.1.1.2.1))),
          (input.2.1, (input.2.2, (input.1.2.2.2, input.1.1.2.2))))) := by
    fun_prop
  let inner : (PhasePoint d × (PhasePoint d × PhasePoint d)) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ := fun input =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
      Q ((input.2.1, (input.2.2, (input.1.1, input.1.2.1))),
        (backG.1, (backG.2, (input.2.2.2, input.1.2.2))))
      ∂reverseContactKernel d epsilon (input.2.2.2, input.1.2.2)
  have integratedSecond := (hQ.comp coordinates).lintegral_kernel_prod_right'
    (κ := secondKernel)
  have innerMeasurable : Measurable inner := by
    simpa only [inner, secondKernel, Kernel.comap_apply, Function.comp_def]
      using integratedSecond
  let firstKernel : Kernel (PhasePoint d × (PhasePoint d × PhasePoint d))
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        (phases.1, phases.2.1)) (by fun_prop)
  let profile : PhasePoint d × (PhasePoint d × PhasePoint d) → ℝ≥0∞ := fun phases =>
    ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d), inner (phases, backF)
      ∂reverseContactKernel d epsilon (phases.1, phases.2.1)
  have integratedFirst := innerMeasurable.lintegral_kernel_prod_right' (κ := firstKernel)
  have profileMeasurable : Measurable profile := by
    simpa only [profile, firstKernel, Kernel.comap_apply] using integratedFirst
  calc
    _ = ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d), profile phases
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
      OriginalNonserialCCJointPairSource.lintegral_joint_eq_three_top_two_reverse data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond firstBond secondBond noEmpty schedule
        hCF hCG hd he hT
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
        ∫⁻ partnerG : PhasePoint d, profile (anchor, (partnerF, partnerG))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (PhasePoint d))
      ∂(volume : Measure (PhasePoint d)) := by
      rw [lintegral_prod _ profileMeasurable.aemeasurable]
      apply lintegral_congr
      intro anchor
      exact lintegral_prod _ (profileMeasurable.comp measurable_prodMk_left).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro anchor
      exact NonserialTwoContactSurfaceOrder.lintegral_top_order_two_reverse_contacts_eq_surfaces
        hd he anchor hQ

end

end Boltzmann.Molecule.OriginalNonserialCCJointSurface
