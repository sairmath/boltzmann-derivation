module

public import Boltzmann.HardSphere.NativeEquatorMeasureIdentity
public import Boltzmann.Molecule.Definition73NativePartnerOutputSurface
public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint

/-!
# The actual partner-output surface in native equator coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed pages 81--82, (9.43)--(9.45). The actual partner-output
surface is composed with the proved full native equator incidence law.
The SAME complete joint test retains both phase pairs and its signed
clock. The second bottom phase remains the actual dependent anchor
when this local identity is subsequently used for another contact.

The ambient polynomial outputJoint supplies a genuinely measurable
paired observable. On every intrinsic perpendicular vector it equals
the actual partnerOutputJoint. Ordinary scalar/perpendicular Tonelli
is proved before applying the exact full incidence measure identity;
no ambient almost-everywhere statement is restricted to a fiber.

The radius coefficient, inverse relative-speed weight, real scalar
positive flux and unnormalized native equator sphere are explicit.
Dimension two retains its atomic perpendicular unit sphere. Native
normals have the sign used by the actual decoder; neither normals nor
clocks are silently reversed. No finite-test, profile-measurability,
L1, source-law or alignment premise is added. This single-surface
identity does not assert a prescribed physical boundary density,
the later Case 3 Jacobian estimate, or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativePartnerEquatorSurface

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open NativePartnerOutputJoint SlotZeroOutputJoint
open HardSphere HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

private theorem outputJoint_eq_partnerOutputJoint
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : CollisionNormal d) (a : ℝ)
    (w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) :
    outputJoint epsilon anchor time omega
        (anchor.2 + a • (omega : Velocity d) + (w : Velocity d))
        (anchor.2 + a • (omega : Velocity d)) =
      partnerOutputJoint epsilon anchor time omega a w := by
  dsimp only [outputJoint, partnerOutputJoint]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · module
        · rfl
      · apply Prod.ext
        · module
        · module
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · module
        · rfl

/-- The genuine slot-zero surface becomes a native equator integral for
the SAME complete joint test, with its signed time and positive scalar flux. -/
theorem lintegral_surface_eq_partner_equator
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : CollisionNormal d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parameters, Q (slotSurfaceDecoder epsilon 0 anchor parameters)
      ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ u : Velocity d, ENNReal.ofReal (‖u‖⁻¹) *
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ) 1,
            (let omega : CollisionNormal d :=
              ⟨((theta : (Submodule.span ℝ
                {(outputNormal omega0 0 u : Velocity d)})ᗮ) : Velocity d), by
                simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                  using theta.property⟩
             ∫⁻ a : ℝ, ENNReal.ofReal a *
               Q (outputJoint epsilon anchor time omega
                 (anchor.2 + a • (omega : Velocity d) + u)
                 (anchor.2 + a • (omega : Velocity d))))
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal omega0 0 u : Velocity d)})ᗮ).toSphere) := by
  rw [NativePartnerOutputSurface.lintegral_surface_eq_partner_output he anchor hQ]
  congr 1
  apply lintegral_congr
  intro time
  let W : (CollisionNormal d × Velocity d) × ℝ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal p.2 *
      Q (outputJoint epsilon anchor time p.1.1
        (anchor.2 + p.2 • (p.1.1 : Velocity d) + p.1.2)
        (anchor.2 + p.2 • (p.1.1 : Velocity d)))
  have coordinates : Measurable
      (fun p : (CollisionNormal d × Velocity d) × ℝ =>
        (anchor, time, p.1.1,
          anchor.2 + p.2 • (p.1.1 : Velocity d) + p.1.2,
          anchor.2 + p.2 • (p.1.1 : Velocity d))) := by
    fun_prop
  have jointMeasurable := (measurable_outputJoint epsilon).comp coordinates
  have tested := hQ.comp jointMeasurable
  have hW : Measurable W := measurable_snd.ennreal_ofReal.mul tested
  have profile : Measurable (fun p : CollisionNormal d × Velocity d =>
      ∫⁻ a : ℝ, W (p, a)) :=
    hW.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have equator :=
    HardSphere.NativeEquatorMeasureIdentity.lintegral_native_perpendicular_eq_equator
      hd omega0 profile
  calc
    _ = ∫⁻ omega : CollisionNormal d,
        (∫⁻ w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ,
          ∫⁻ a : ℝ, W ((omega, (w : Velocity d)), a))
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro omega
      let K := (Submodule.span ℝ {(omega : Velocity d)})ᗮ
      have sectionCoordinates : Measurable (fun p : ℝ × K =>
          ((omega, (p.2 : Velocity d)), p.1)) := by
        fun_prop
      have sectionMeasurable := hW.comp sectionCoordinates
      calc
        _ = ∫⁻ a : ℝ, ∫⁻ w : K, W ((omega, (w : Velocity d)), a) := by
          apply lintegral_congr
          intro a
          refine (lintegral_const_mul' (μ := (volume : Measure K))
            (ENNReal.ofReal a)
            (fun w : K => Q (partnerOutputJoint epsilon anchor time omega a w))
            ENNReal.ofReal_ne_top).symm.trans ?_
          apply lintegral_congr
          intro w
          dsimp only [W]
          rw [outputJoint_eq_partnerOutputJoint]
        _ = _ := lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = _ := by
      simpa only [W] using equator

end

end Boltzmann.Molecule.NativePartnerEquatorSurface
