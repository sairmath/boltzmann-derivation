module

public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable

/-!
# Two C contacts sharing the first contact's actual bottom-second phase


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed81--82,
(9.41). The first supplied anchor remains in original top slot zero.
The second reverse contact is anchored at the first contact's actual
bottom SECOND phase, not its first bottom or an independent parameter.
Both complete ordered contact joints and both signed clocks remain in
the SAME arbitrary measurable nonnegative test, including infinite values.

The actual surface profile is measurable by its existing native surface
construction. Genuine Tonelli also puts both complementary native top
phases first, while leaving the second reverse kernel dependent on the
first output. No source equality, profile measurability, finite mass,
contact, alignment or conditional-fiber premise is added.

These are local two-contact source identities. They do not identify a
whole molecule's scheduled source, impose a fixed G bottom phase, or
assert the later equator/Jacobian law or unrestricted physical Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonserialTwoContactSurfaceOrder

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open ContactSurfaceProfileMeasurable
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Both actual reverse C kernels become their native surfaces, with
the literal first bottom-second phase kept as the second anchor. -/
theorem lintegral_two_reverse_contacts_eq_surfaces
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) {Q : ContactJoint d × ContactJoint d → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ partnerF : PhasePoint d,
      ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ partnerG : PhasePoint d,
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((backF.1, (backF.2, (anchor, partnerF))),
              (backG.1, (backG.2, (backF.2.2, partnerG))))
            ∂reverseContactKernel d epsilon (backF.2.2, partnerG)
          ∂(volume : Measure (PhasePoint d))
        ∂reverseContactKernel d epsilon (anchor, partnerF)
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ parametersF : SurfaceParameters d,
        let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
        ∫⁻ parametersG : SurfaceParameters d,
          Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
          ∂surfaceParameterMeasure epsilon jointF.2.1.2
        ∂surfaceParameterMeasure epsilon anchor := by
  let H : ContactJoint d → ℝ≥0∞ := fun jointF =>
    ∫⁻ parametersG : SurfaceParameters d,
      Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
      ∂surfaceParameterMeasure epsilon jointF.2.1.2
  have hH : Measurable H :=
    measurable_surface_profile epsilon 0 (fun jointF : ContactJoint d => jointF.2.1.2)
      measurable_snd.fst.snd hQ
  calc
    _ = ∫⁻ partnerF : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          H (backF.1, (backF.2, (anchor, partnerF)))
          ∂reverseContactKernel d epsilon (anchor, partnerF)
        ∂(volume : Measure (PhasePoint d)) := by
      apply lintegral_congr
      intro partnerF
      apply lintegral_congr
      intro backF
      have sectionMeasurable : Measurable (fun jointG : ContactJoint d =>
          Q ((backF.1, (backF.2, (anchor, partnerF))), jointG)) :=
        hQ.comp (measurable_const.prodMk measurable_id)
      simpa only [H, topAtSlot, ite_true] using
        lintegral_reverseContact_atSlot_surface hd he 0 backF.2.2 sectionMeasurable
    _ = _ := by
      simpa only [H, topAtSlot, ite_true] using
        lintegral_reverseContact_atSlot_surface hd he 0 anchor hH

/-- Put both native complementary top phases before the reverse outputs,
without changing the actual bottom-second dependence of the G contact. -/
theorem lintegral_top_order_two_reverse_contacts_eq_surfaces
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) {Q : ContactJoint d × ContactJoint d → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ partnerF : PhasePoint d,
      ∫⁻ partnerG : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((backF.1, (backF.2, (anchor, partnerF))),
              (backG.1, (backG.2, (backF.2.2, partnerG))))
            ∂reverseContactKernel d epsilon (backF.2.2, partnerG)
          ∂reverseContactKernel d epsilon (anchor, partnerF)
        ∂(volume : Measure (PhasePoint d))
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ parametersF : SurfaceParameters d,
        let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
        ∫⁻ parametersG : SurfaceParameters d,
          Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
          ∂surfaceParameterMeasure epsilon jointF.2.1.2
        ∂surfaceParameterMeasure epsilon anchor := by
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d)))
    infer_instance
  calc
    _ = ∫⁻ partnerF : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ partnerG : PhasePoint d,
            ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
              Q ((backF.1, (backF.2, (anchor, partnerF))),
                (backG.1, (backG.2, (backF.2.2, partnerG))))
              ∂reverseContactKernel d epsilon (backF.2.2, partnerG)
            ∂(volume : Measure (PhasePoint d))
          ∂reverseContactKernel d epsilon (anchor, partnerF)
        ∂(volume : Measure (PhasePoint d)) := by
      apply lintegral_congr
      intro partnerF
      let secondKernel :
          Kernel (PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)))
            (ℝ × (PhasePoint d × PhasePoint d)) :=
        (reverseContactKernel d epsilon).comap
          (fun p : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
            (p.2.2.2, p.1)) (by fun_prop)
      have coordinates : Measurable
          (fun p : (PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) ×
              (ℝ × (PhasePoint d × PhasePoint d)) =>
            ((p.1.2.1, (p.1.2.2, (anchor, partnerF))),
              (p.2.1, (p.2.2, (p.1.2.2.2, p.1.1))))) := by
        fun_prop
      have integrated := (hQ.comp coordinates).lintegral_kernel_prod_right'
        (κ := secondKernel)
      have profile : Measurable
          (fun p : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
            ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
              Q ((p.2.1, (p.2.2, (anchor, partnerF))),
                (backG.1, (backG.2, (p.2.2.2, p.1))))
              ∂reverseContactKernel d epsilon (p.2.2.2, p.1)) := by
        simpa only [secondKernel, Kernel.comap_apply, Function.comp_def] using integrated
      exact lintegral_lintegral_swap profile.aemeasurable
    _ = _ := lintegral_two_reverse_contacts_eq_surfaces hd he anchor hQ

end

end Boltzmann.Molecule.NonserialTwoContactSurfaceOrder
