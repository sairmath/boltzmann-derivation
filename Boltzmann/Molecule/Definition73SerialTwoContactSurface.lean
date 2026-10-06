module

public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable

/-!
# Two serial C contacts with their actual dependent surface anchor

Locked arXiv:2408.07818v3, P9.3(2) Case 1, printed79--80, (9.30)--(9.33).
The second contact is anchored at the first actual bottom-first phase.
Both original ordered pairs and both signed clocks remain in one arbitrary
measurable nonnegative test. This is an exact iterated reverse-kernel law,
not yet its identification with a whole molecule's scheduled joint source.
No mixed fixed-end conditional law or independent second contact is assumed.


-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialTwoContactSurface

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open ContactSurfaceProfileMeasurable
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The two real reverse C kernels equal their two independently constructed
contact surfaces, with the shared phase kept as a dependent anchor. -/
theorem lintegral_two_reverse_contacts_eq_surfaces
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) {Q : ContactJoint d × ContactJoint d → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ partnerF : PhasePoint d,
      ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ partnerG : PhasePoint d,
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((backF.1, (backF.2, (anchor, partnerF))),
              (backG.1, (backG.2, (backF.2.1, partnerG))))
            ∂reverseContactKernel d epsilon (backF.2.1, partnerG)
          ∂(volume : Measure (PhasePoint d))
        ∂reverseContactKernel d epsilon (anchor, partnerF)
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ parametersF : SurfaceParameters d,
        let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
        ∫⁻ parametersG : SurfaceParameters d,
          Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
          ∂surfaceParameterMeasure epsilon jointF.2.1.1
        ∂surfaceParameterMeasure epsilon anchor := by
  let H : ContactJoint d → ℝ≥0∞ := fun jointF =>
    ∫⁻ parametersG : SurfaceParameters d,
      Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
      ∂surfaceParameterMeasure epsilon jointF.2.1.1
  have hH : Measurable H :=
    measurable_surface_profile epsilon 0 (fun jointF : ContactJoint d => jointF.2.1.1)
      measurable_snd.fst.fst hQ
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
        lintegral_reverseContact_atSlot_surface hd he 0 backF.2.1 sectionMeasurable
    _ = _ := by
      simpa only [H, topAtSlot, ite_true] using
        lintegral_reverseContact_atSlot_surface hd he 0 anchor hH

end

end Boltzmann.Molecule.SerialTwoContactSurface
