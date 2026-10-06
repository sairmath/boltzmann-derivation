module

public import Boltzmann.HardSphere.NativePartnerOutputPositiveFlux
public import Boltzmann.Molecule.Definition73NativePartnerOutputJoint
public import Boltzmann.Molecule.Definition73NativeContactSurfaceAngular

/-!
# The actual contact surface in partner-output normal/perpendicular coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed pages 81--82, (9.41)--(9.43). This is the exact single-contact
normal/perpendicular substitution with the second recovered velocity,
not the first-output polar substitution used for the earlier cases.
The SAME complete joint test keeps both phase pairs and the signed clock.
Native normal omega is the negative of the paper's separation normal;
no physical slot, velocity or time is silently reversed.

The radius power, unnormalized sphere measure, signed real scalar and
intrinsic perpendicular volume are explicit. Tonelli measurability is
derived before reordering. No finite test, L1, source or conditional
fiber premise is added. This is not the subsequent zero-offset equator
reciprocity, the two-contact Jacobian estimate or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativePartnerOutputSurface

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open NativePartnerOutputJoint
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The genuine first-slot contact surface, preserving its complete joint,
becomes native normal/perpendicular coordinates for the second output. -/
theorem lintegral_surface_eq_partner_output
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parameters, Q (slotSurfaceDecoder epsilon 0 anchor parameters)
      ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ a : ℝ, ENNReal.ofReal a *
            (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
              Q (partnerOutputJoint epsilon anchor time omega a w))
            ∂(volume : Measure ℝ)
          ∂HardSphere.collisionSphereMeasure d := by
  let H : SurfaceParameters d → ℝ≥0∞ :=
    fun parameters => Q (slotSurfaceDecoder epsilon 0 anchor parameters)
  have hH : Measurable H := hQ.comp
    (measurable_slotSurfaceDecoder epsilon 0 anchor)
  let W : (Velocity d × ℝ) × HardSphere.CollisionNormal d → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 p.1.1
      (p.2 : Velocity d)) 0) *
      H (p.1.1, (p.1.2, epsilon • (p.2 : Velocity d)))
  have hW : Measurable W := by
    have flux : Measurable (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 p.1.1
          (p.2 : Velocity d)) 0)) := by
      unfold HardSphere.collisionCoefficient
      fun_prop
    exact flux.mul (hH.comp (by fun_prop))
  have angularProfile : Measurable (fun p : Velocity d × ℝ =>
      ∫⁻ omega : HardSphere.CollisionNormal d, W (p, omega)
        ∂HardSphere.collisionSphereMeasure d) :=
    hW.lintegral_prod_right' (ν := HardSphere.collisionSphereMeasure d)
  change (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) = _
  rw [NativeContactSurfaceAngular.lintegral_surfaceParameterMeasure_eq_angular he anchor hH]
  congr 1
  change (∫⁻ u : Velocity d, ∫⁻ time : ℝ,
    ∫⁻ omega : HardSphere.CollisionNormal d, W ((u, time), omega)
      ∂HardSphere.collisionSphereMeasure d) = _
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ u : Velocity d,
        ∫⁻ omega : HardSphere.CollisionNormal d, W ((u, time), omega)
          ∂HardSphere.collisionSphereMeasure d :=
      lintegral_lintegral_swap angularProfile.aemeasurable
    _ = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ u : Velocity d, W ((u, time), omega)
          ∂(volume : Measure (Velocity d))
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro time
      have test : Measurable (fun p : Velocity d × HardSphere.CollisionNormal d =>
          W ((p.1, time), p.2)) := hW.comp (by fun_prop)
      exact lintegral_lintegral_swap test.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      have test : Measurable (fun p : Velocity d × Velocity d =>
          H (p.1, (time, epsilon • (omega : Velocity d)))) := hH.comp (by fun_prop)
      have native := HardSphere.NativePartnerOutputPositiveFlux.lintegral_partner_output_positive_flux
        anchor.2 omega test
      have coefficient (u : Velocity d) :
          -HardSphere.collisionCoefficient anchor.2 u (omega : Velocity d) =
            inner ℝ (u - anchor.2) (omega : Velocity d) := by
        simp only [HardSphere.collisionCoefficient, inner_sub_left]
        ring
      simpa only [W, H, coefficient, ENNReal.ofReal_max, ENNReal.ofReal_zero,
        max_eq_left (show (0 : ℝ≥0∞) ≤ _ from zero_le),
        slotSurfaceDecoder_zero_eq_partnerOutputJoint he]
        using native

end

end Boltzmann.Molecule.NativePartnerOutputSurface
