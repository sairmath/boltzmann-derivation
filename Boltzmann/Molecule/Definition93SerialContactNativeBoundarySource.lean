module

public import Boltzmann.Molecule.Definition73SerialFirstOutputSecondForward
public import Boltzmann.Molecule.Definition73SecondForwardNativeProfileAngular
public import Boltzmann.Molecule.Definition93SecondForwardNativeProfileIncidence
public import Boltzmann.Molecule.Definition93CrossBottomNativeClockOrder
public import Boltzmann.Molecule.Definition93CrossBottomIncidenceBoundaryPosition
public import Boltzmann.Molecule.Definition93CrossBottomBoundaryClockOrder
public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The complete serial two-contact source in native boundary coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed80--81,
(9.35)--(9.40). The original three-phase source order used by joint
reversal is first rearranged by native Tonelli. The existing first-output,
second-forward, angular, incidence and boundary-position identities then
retain the SAME arbitrary measurable test of both complete contact joints.

Both native radius factors, both signed clocks, alpha flux, inverse clock
gap, real height exponent and native perpendicular sphere remain literal.
The dimension-two native zero-sphere is not replaced by an ambient law.
Equal clocks are discarded only under ordinary real time volume. Tests
and integrals may be infinite. No molecule, time-domain, support, supplied
source/profile identity or prescribed-fixed-boundary law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialContactNativeBoundarySource

open MeasureTheory ProbabilityTheory FixedTopContactSurface SlotZeroOutputJoint
open CollisionJointReversal
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_outer_partner_eq_top_order
    {d : ℕ} (epsilon : ℝ)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
      ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          Q ((f.1, (f.2, topF)), (g.1, (g.2, (f.2.1, c))))
          ∂reverseContactKernel d epsilon (f.2.1, c)
        ∂reverseContactKernel d epsilon topF
      ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
        ∫⁻ partnerG : PhasePoint d,
          ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
            ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
              Q ((f.1, (f.2, (anchor, partnerF))),
                (g.1, (g.2, (f.2.1, partnerG))))
              ∂reverseContactKernel d epsilon (f.2.1, partnerG)
            ∂reverseContactKernel d epsilon (anchor, partnerF) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  let firstKernel : Kernel ((PhasePoint d × PhasePoint d) × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap Prod.fst measurable_fst
  let secondKernel : Kernel
      (((PhasePoint d × PhasePoint d) × PhasePoint d) ×
        (ℝ × (PhasePoint d × PhasePoint d)))
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun p => (p.2.2.1, p.1.2)) (by fun_prop)
  have coordinates : Measurable
      (fun p : (((PhasePoint d × PhasePoint d) × PhasePoint d) ×
          (ℝ × (PhasePoint d × PhasePoint d))) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        ((p.1.2.1, (p.1.2.2, p.1.1.1)),
          (p.2.1, (p.2.2, (p.1.2.2.1, p.1.1.2))))) := by
    fun_prop
  have innerMeasurable := (hQ.comp coordinates).lintegral_kernel_prod_right'
    (κ := secondKernel)
  have integrated := innerMeasurable.lintegral_kernel_prod_right' (κ := firstKernel)
  let profile : ((PhasePoint d × PhasePoint d) × PhasePoint d) → ℝ≥0∞ := fun p =>
    ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
      ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
        Q ((f.1, (f.2, p.1)), (g.1, (g.2, (f.2.1, p.2))))
        ∂reverseContactKernel d epsilon (f.2.1, p.2)
      ∂reverseContactKernel d epsilon p.1
  have measurableProfile : Measurable profile := by
    simpa only [profile, firstKernel, secondKernel, Kernel.comap_apply,
      Function.comp_def] using integrated
  calc
    _ = ∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ c : PhasePoint d,
        profile (topF, c)
        ∂(volume : Measure (PhasePoint d))
      ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      (lintegral_lintegral_swap measurableProfile.aemeasurable).symm
    _ = _ := lintegral_prod _
      (measurableProfile.lintegral_prod_right' (ν := (volume : Measure (PhasePoint d)))).aemeasurable

set_option maxHeartbeats 800000 in
/-- The genuine serial kernel00 source has the exact native boundary-pair
profile for the SAME complete two-joint test, without a finite-test premise. -/
theorem lintegral_two_reverse_contacts_eq_native_boundary
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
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
    (∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
      ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          Q ((f.1, (f.2, topF)), (g.1, (g.2, (f.2.1, c))))
          ∂reverseContactKernel d epsilon (f.2.1, c)
        ∂reverseContactKernel d epsilon topF
      ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
      ∂(volume : Measure (PhasePoint d))) =
      (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1))) *
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
            H ((pair, (timeF, timeG)), alpha))
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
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
  have positiveDimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have finiteCoefficient : c ≠ ∞ := ENNReal.ofReal_ne_top
  let P : Velocity d → ℝ → ContactJoint d → ℝ≥0∞ := fun velocity timeF jointG =>
    let shared := jointG.2.2.1
    let anchor : PhasePoint d :=
      (shared.1 + timeF • (shared.2 - velocity), velocity)
    ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon anchor timeF (outputNormal omega0 velocity shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  let angular : Velocity d → ℝ → ℝ≥0∞ := fun velocity timeF =>
    ∫⁻ z7 : PhasePoint d, ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ,
      ∫⁻ eta : HardSphere.CollisionNormal d,
        ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
          P velocity timeF (forwardJoint epsilon z7 timeG eta v6)
        ∂HardSphere.collisionSphereMeasure d
  have extractCoefficient :
      (∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, c * angular velocity timeF) =
        c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, angular velocity timeF := by
    calc
      _ = ∫⁻ velocity : Velocity d, c * ∫⁻ timeF : ℝ, angular velocity timeF := by
        apply lintegral_congr
        intro velocity
        exact lintegral_const_mul' _ _ finiteCoefficient
      _ = _ := lintegral_const_mul' _ _ finiteCoefficient
  have angularToBoundary :
      (∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, angular velocity timeF) =
        ∫⁻ pair : PhasePoint d × PhasePoint d,
          (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
            H ((pair, (timeF, timeG)), alpha))
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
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
        refine (CrossBottomNativeClockOrder.lintegral_velocity_clock_eq_clock_velocity
          epsilon velocity timeF z7 omega0 hQ).trans ?_
        apply lintegral_congr_ae
        filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
        exact (SecondForwardNativeProfileIncidence.lintegral_angular_profile_eq_incidence
          hd he velocity timeF timeG clockDifferent.symm z7 omega0 hQ).trans
          (CrossBottomIncidenceBoundaryPosition.lintegral_incidence_eq_boundary_position
            epsilon velocity timeF timeG clockDifferent.symm z7 omega0 hQ)
      _ = _ :=
        CrossBottomBoundaryClockOrder.lintegral_velocity_clocks_boundary_position_eq_pair_clocks
          integrated
  calc
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ partnerF : PhasePoint d,
        ∫⁻ partnerG : PhasePoint d,
          ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
            ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
              Q ((f.1, (f.2, (anchor, partnerF))),
                (g.1, (g.2, (f.2.1, partnerG))))
              ∂reverseContactKernel d epsilon (f.2.1, partnerG)
            ∂reverseContactKernel d epsilon (anchor, partnerF) :=
      lintegral_outer_partner_eq_top_order epsilon hQ
    _ = c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ,
        ∫⁻ bottomPairG : PhasePoint d × PhasePoint d,
          ∫⁻ outG : ℝ × (PhasePoint d × PhasePoint d),
            P velocity timeF (outG.1, (bottomPairG, outG.2))
            ∂definition73RegularContactKernel d .C (epsilon, bottomPairG) :=
      SerialFirstOutputSecondForward.lintegral_two_reverse_contacts_eq_first_output_second_forward
        hd he omega0 hQ
    _ = c * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, c * angular velocity timeF := by
      apply congrArg (fun value : ℝ≥0∞ => c * value)
      apply lintegral_congr
      intro velocity
      apply lintegral_congr
      intro timeF
      exact SecondForwardNativeProfileAngular.lintegral_forward_profile_eq_angular
        positiveDimension he velocity timeF omega0 hQ
    _ = (c * c) * ∫⁻ velocity : Velocity d, ∫⁻ timeF : ℝ, angular velocity timeF := by
      rw [extractCoefficient, mul_assoc]
    _ = (c * c) * ∫⁻ pair : PhasePoint d × PhasePoint d,
        (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
          H ((pair, (timeF, timeG)), alpha))
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      congrArg (fun value : ℝ≥0∞ => (c * c) * value) angularToBoundary
    _ = _ := rfl

end

end Boltzmann.Molecule.SerialContactNativeBoundarySource
