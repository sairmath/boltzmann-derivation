module

public import Boltzmann.Molecule.Definition73SerialTwoContactSurface

/-!
# Native top-order integration for two dependent serial C contacts



Locked arXiv:2408.07818v3, (9.30)--(9.32), printed pages 79--80.
The two native complementary top phases are integrated before the
actual reverse contact outputs. The second top phase can be commuted
through the first reverse kernel because that kernel does not depend
on it. The second reverse kernel still depends on the actual first
bottom-first phase, and the SAME complete two-contact test is retained.

The required joint measurability follows from that actual second kernel
and its proved s-finiteness. No independent-second-contact, source-law,
finite-test, or measurable-profile premise is introduced. The theorem
does not yet identify this local law with a whole molecule's raw source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialTwoContactTopOrder

open MeasureTheory ProbabilityTheory
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Genuine nonnegative Tonelli puts both native top phases first and
then applies the exact two-surface law, keeping the dependent shared phase. -/
theorem lintegral_top_order_two_reverse_contacts_eq_surfaces
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) {Q : ContactJoint d × ContactJoint d → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ partnerF : PhasePoint d,
      ∫⁻ partnerG : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((backF.1, (backF.2, (anchor, partnerF))),
              (backG.1, (backG.2, (backF.2.1, partnerG))))
            ∂reverseContactKernel d epsilon (backF.2.1, partnerG)
          ∂reverseContactKernel d epsilon (anchor, partnerF)
        ∂(volume : Measure (PhasePoint d))
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ parametersF : SurfaceParameters d,
        let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
        ∫⁻ parametersG : SurfaceParameters d,
          Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
          ∂surfaceParameterMeasure epsilon jointF.2.1.1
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
                (backG.1, (backG.2, (backF.2.1, partnerG))))
              ∂reverseContactKernel d epsilon (backF.2.1, partnerG)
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
            (p.2.2.1, p.1)) (by fun_prop)
      have coordinates : Measurable
          (fun p : (PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) ×
              (ℝ × (PhasePoint d × PhasePoint d)) =>
            ((p.1.2.1, (p.1.2.2, (anchor, partnerF))),
              (p.2.1, (p.2.2, (p.1.2.2.1, p.1.1))))) := by
        fun_prop
      have integrated := (hQ.comp coordinates).lintegral_kernel_prod_right'
        (κ := secondKernel)
      have profile : Measurable
          (fun p : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
            ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
              Q ((p.2.1, (p.2.2, (anchor, partnerF))),
                (backG.1, (backG.2, (p.2.2.1, p.1))))
              ∂reverseContactKernel d epsilon (p.2.2.1, p.1)) := by
        simpa only [secondKernel, Kernel.comap_apply, Function.comp_def] using integrated
      exact lintegral_lintegral_swap profile.aemeasurable
    _ = _ := SerialTwoContactSurface.lintegral_two_reverse_contacts_eq_surfaces
      hd he anchor hQ

end

end Boltzmann.Molecule.SerialTwoContactTopOrder
