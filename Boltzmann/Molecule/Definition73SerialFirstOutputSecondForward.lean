module

public import Boltzmann.Molecule.Definition73FirstOutputSharedPhaseShear
public import Boltzmann.Molecule.Definition73SerialTwoContactTopOrder

/-!
# A first output contact followed by the genuine forward second contact



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed80--81,
(9.35)--(9.37). Both complete original contact joints remain in the SAME
nonnegative measurable test. First integrate the original first anchor
and use the coefficient-one position shear to obtain native volume on
the shared phase. Native-fiber Tonelli then exposes native volume on the
WHOLE second top pair. Only at that point apply the proved joint reversal
to the actual forward C kernel. Its shared phase is the first actual
output phase, not an independently supplied or prescribed phase.

The original signed clocks, all four phase pairs, the first intrinsic
perpendicular measure, radius factor and real inverse velocity power
are retained. No restriction of an ambient almost-everywhere identity to
a singular first-contact slice, measurable-profile premise, finite-test
premise, supplied source equality or every-fixed physical law is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialFirstOutputSecondForward

open MeasureTheory ProbabilityTheory FixedTopContactSurface SlotZeroOutputJoint
open CollisionJointReversal HardSphere.ActualOutputNormal
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem lintegral_first_fiber_swap_reverse_contact
    {d : ℕ} (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (velocity : Velocity d) (time : ℝ) (shared : PhasePoint d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ w : (Submodule.span ℝ
        {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
      ∫⁻ partner : PhasePoint d, ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
        Q (outputJoint epsilon
            (shared.1 + time • (shared.2 - velocity), velocity) time
            (outputNormal omega0 velocity shared.2)
            (shared.2 + (w : Velocity d)) shared.2,
          (back.1, (back.2, (shared, partner))))
          ∂reverseContactKernel d epsilon (shared, partner)) =
      ∫⁻ partner : PhasePoint d, ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
        (∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon
              (shared.1 + time • (shared.2 - velocity), velocity) time
              (outputNormal omega0 velocity shared.2)
              (shared.2 + (w : Velocity d)) shared.2,
            (back.1, (back.2, (shared, partner)))))
        ∂reverseContactKernel d epsilon (shared, partner) := by
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let K := (Submodule.span ℝ {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ
  let first : K → ContactJoint d := fun w => outputJoint epsilon
    (shared.1 + time • (shared.2 - velocity), velocity) time
    (outputNormal omega0 velocity shared.2) (shared.2 + (w : Velocity d)) shared.2
  have firstCoordinates : Measurable (fun w : K =>
      ((shared.1 + time • (shared.2 - velocity), velocity), time,
        outputNormal omega0 velocity shared.2, shared.2 + (w : Velocity d), shared.2)) := by
    fun_prop
  have hfirst : Measurable first := (measurable_outputJoint epsilon).comp firstCoordinates
  let secondKernel : Kernel (K × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun p : K × PhasePoint d => (shared, p.2))
      (measurable_const.prodMk measurable_snd)
  have coordinates : Measurable
      (fun p : (K × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
        (first p.1.1, (p.2.1, (p.2.2, (shared, p.1.2))))) :=
    (hfirst.comp measurable_fst.fst).prodMk
      (measurable_snd.fst.prodMk
        (measurable_snd.snd.prodMk (measurable_const.prodMk measurable_fst.snd)))
  have integrated := (hQ.comp coordinates).lintegral_kernel_prod_right'
    (κ := secondKernel)
  have profile : Measurable (fun p : K × PhasePoint d =>
      ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
        Q (first p.1, (back.1, (back.2, (shared, p.2))))
        ∂reverseContactKernel d epsilon (shared, p.2)) := by
    simpa only [secondKernel, Kernel.comap_apply, Function.comp_def] using integrated
  change (∫⁻ w : K, ∫⁻ partner : PhasePoint d,
      ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
        Q (first w, (back.1, (back.2, (shared, partner))))
        ∂reverseContactKernel d epsilon (shared, partner)) =
    ∫⁻ partner : PhasePoint d, ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
      (∫⁻ w : K, Q (first w, (back.1, (back.2, (shared, partner)))))
      ∂reverseContactKernel d epsilon (shared, partner)
  calc
    _ = ∫⁻ partner : PhasePoint d, ∫⁻ w : K,
        ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
          Q (first w, (back.1, (back.2, (shared, partner))))
          ∂reverseContactKernel d epsilon (shared, partner) :=
      lintegral_lintegral_swap profile.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro partner
      have sectionCoordinates : Measurable
          (fun p : K × (ℝ × (PhasePoint d × PhasePoint d)) =>
            (first p.1, (p.2.1, (p.2.2, (shared, partner))))) :=
        (hfirst.comp measurable_fst).prodMk
          (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))
      exact lintegral_lintegral_swap (hQ.comp sectionCoordinates).aemeasurable

/-- After the first actual output shear, the second whole native pair can
be reversed genuinely. Its first output phase supplies the same shared
phase to the complete first joint in the original test. -/
theorem lintegral_two_reverse_contacts_eq_first_output_second_forward
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
      ∫⁻ partnerG : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((backF.1, (backF.2, (anchor, partnerF))),
              (backG.1, (backG.2, (backF.2.1, partnerG))))
              ∂reverseContactKernel d epsilon (backF.2.1, partnerG)
            ∂reverseContactKernel d epsilon (anchor, partnerF)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ,
          ∫⁻ bottomPairG : PhasePoint d × PhasePoint d,
            ∫⁻ outG : ℝ × (PhasePoint d × PhasePoint d),
              (let shared := outG.2.1
              ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ w : (Submodule.span ℝ
                    {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
                  Q (outputJoint epsilon
                      (shared.1 + timeF • (shared.2 - velocity), velocity) timeF
                      (outputNormal omega0 velocity shared.2)
                      (shared.2 + (w : Velocity d)) shared.2,
                    (outG.1, (bottomPairG, outG.2))))
              ∂definition73RegularContactKernel d .C (epsilon, bottomPairG) := by
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let H : ContactJoint d → ℝ≥0∞ := fun first =>
    ∫⁻ partner : PhasePoint d, ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
      Q (first, (back.1, (back.2, (first.2.1.1, partner))))
      ∂reverseContactKernel d epsilon (first.2.1.1, partner)
  let secondKernel : Kernel (ContactJoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun p : ContactJoint d × PhasePoint d => (p.1.2.1.1, p.2)) (by fun_prop)
  have coordinates : Measurable
      (fun p : (ContactJoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
        (p.1.1, (p.2.1, (p.2.2, (p.1.1.2.1.1, p.1.2))))) := by
    fun_prop
  have integrated := (hQ.comp coordinates).lintegral_kernel_prod_right'
    (κ := secondKernel)
  have secondProfile : Measurable (fun p : ContactJoint d × PhasePoint d =>
      ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
        Q (p.1, (back.1, (back.2, (p.1.2.1.1, p.2))))
        ∂reverseContactKernel d epsilon (p.1.2.1.1, p.2)) := by
    simpa only [secondKernel, Kernel.comap_apply, Function.comp_def] using integrated
  have hH : Measurable H := secondProfile.lintegral_prod_right'
  calc
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          H (backF.1, (backF.2, (anchor, partnerF)))
          ∂reverseContactKernel d epsilon (anchor, partnerF) := by
      apply lintegral_congr
      intro anchor
      exact (SerialTwoContactTopOrder.lintegral_top_order_two_reverse_contacts_eq_surfaces
        (by omega) he anchor hQ).trans
        (SerialTwoContactSurface.lintegral_two_reverse_contacts_eq_surfaces
          (by omega) he anchor hQ).symm
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ shared : PhasePoint d,
          ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
            ∫⁻ w : (Submodule.span ℝ
                {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
              H (outputJoint epsilon
                (shared.1 + timeF • (shared.2 - velocity), velocity) timeF
                (outputNormal omega0 velocity shared.2)
                (shared.2 + (w : Velocity d)) shared.2) :=
      FirstOutputSharedPhaseShear.lintegral_reverseContact_eq_shared_phase hd he omega0 hH
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro velocity
      apply lintegral_congr
      intro timeF
      let A : ContactJoint d → PhasePoint d := fun jointG =>
        (jointG.2.2.1.1 + timeF • (jointG.2.2.1.2 - velocity), velocity)
      have hA : Measurable A := by fun_prop
      have tested : Measurable (fun p : ContactJoint d × ContactJoint d => Q (p.2, p.1)) :=
        hQ.comp (measurable_snd.prodMk measurable_fst)
      have fiber := SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
        epsilon omega0 A hA tested
      have profileCoordinates : Measurable (fun jointG : ContactJoint d =>
          (jointG, (timeF, jointG.2.2.1.2))) :=
        measurable_id.prodMk (measurable_const.prodMk measurable_snd.snd.fst.snd)
      have profile := fiber.comp profileCoordinates
      let J : ContactJoint d → ℝ≥0∞ := fun jointG =>
        ENNReal.ofReal (‖jointG.2.2.1.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ w : (Submodule.span ℝ
              {(outputNormal omega0 velocity jointG.2.2.1.2 : Velocity d)})ᗮ,
            Q (outputJoint epsilon (A jointG) timeF
                (outputNormal omega0 velocity jointG.2.2.1.2)
                (jointG.2.2.1.2 + (w : Velocity d)) jointG.2.2.1.2,
              jointG)
      have weight : Measurable (fun jointG : ContactJoint d =>
          ENNReal.ofReal (‖jointG.2.2.1.2 - velocity‖ ^ (-((d : ℝ) - 2)))) := by
        fun_prop
      have hJ : Measurable J := weight.mul profile
      have reverseTest : Measurable
          (fun p : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
            J (p.2.1, (p.2.2, p.1))) :=
        hJ.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
      have hReverse := reverseTest.lintegral_kernel_prod_right'
        (κ := reverseContactKernel d epsilon)
      calc
        _ = ∫⁻ shared : PhasePoint d, ∫⁻ partner : PhasePoint d,
            ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
              J (back.1, (back.2, (shared, partner)))
              ∂reverseContactKernel d epsilon (shared, partner) := by
          apply lintegral_congr
          intro shared
          have sharedReadback (w : (Submodule.span ℝ
              {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ) :
              (outputJoint epsilon
                (shared.1 + timeF • (shared.2 - velocity), velocity) timeF
                (outputNormal omega0 velocity shared.2)
                (shared.2 + (w : Velocity d)) shared.2).2.1.1 = shared := by
            simp only [outputJoint, add_sub_cancel_right, Prod.mk.eta]
          simp only [H, sharedReadback]
          rw [lintegral_first_fiber_swap_reverse_contact epsilon omega0 velocity timeF shared hQ]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply lintegral_congr
          intro partner
          exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ = ∫⁻ topPair : PhasePoint d × PhasePoint d,
            ∫⁻ back : ℝ × (PhasePoint d × PhasePoint d),
              J (back.1, (back.2, topPair))
              ∂reverseContactKernel d epsilon topPair :=
          (lintegral_prod _ hReverse.aemeasurable).symm
        _ = _ := (lintegral_collisionRegularContact_eq_reverseContactKernel
          (by omega) he hJ).symm

end

end Boltzmann.Molecule.SerialFirstOutputSecondForward
