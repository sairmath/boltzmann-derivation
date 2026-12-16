module

public import Boltzmann.Molecule.Definition73FixedTopContactSurface

/-!
# Original signed-time contact surface with its native positive flux

Locked arXiv:2408.07818v3, P9.3(2) Case 1, (9.30)--(9.32), printed79--80.
Expand the actual independently constructed surface measure using its
native partner velocity, original signed clock and unnormalized sphere.
No velocity or time is reversed. The literal reverse surface flux becomes
the positive incoming-to-output flux used by ActualPositiveFluxOutput.
The original epsilon^(d-1) surface factor and SAME full parameter test remain.
This does not yet perform the output-velocity substitution or compose atoms.


-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeContactSurfaceAngular

open MeasureTheory FixedTopContactSurface
open scoped ENNReal InnerProductSpace

noncomputable section

/-- At the actual radius, the denominator cancels without changing the
normal, partner, anchor or signed clock. -/
theorem reverseSurfaceFlux_unitRadius {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (u : Velocity d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) :
    reverseSurfaceFlux epsilon anchor (u, (time, epsilon • (omega : Velocity d))) =
      ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
        (omega : Velocity d)) 0) := by
  have coefficient : -HardSphere.collisionCoefficient anchor.2 u (omega : Velocity d) =
      inner ℝ (u - anchor.2) (omega : Velocity d) := by
    simp only [HardSphere.collisionCoefficient, inner_sub_left]
    ring
  rw [coefficient, reverseSurfaceFlux, inner_smul_right]
  have quotient (a : ℝ) : -(epsilon * a) / epsilon = -a := by
    field_simp [he.ne']
  rw [quotient]
  congr 1
  simpa only [neg_zero, neg_neg] using congrArg (fun x : ℝ => -x)
    (min_neg_neg (inner ℝ (u - anchor.2) (omega : Velocity d)) 0)

/-- Native angular coordinates for the SAME arbitrary measurable test,
including infinite values and the original real clock, with scalar one
apart from the explicitly retained radius power. -/
theorem lintegral_surfaceParameterMeasure_eq_angular
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    {H : SurfaceParameters d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ u : Velocity d, ∫⁻ time : ℝ,
          ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
              (omega : Velocity d)) 0) *
              H (u, (time, epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
  letI : IsFiniteMeasure (definition73RadialContactMeasure d epsilon) :=
    ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩
  let W : SurfaceParameters d → ℝ≥0∞ := fun parameters =>
    reverseSurfaceFlux epsilon anchor parameters * H parameters
  have hW : Measurable W := (measurable_reverseSurfaceFlux epsilon anchor).mul hH
  have native :
      (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) =
        ∫⁻ u : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Velocity d,
          W (u, (time, radius)) ∂definition73RadialContactMeasure d epsilon := by
    rw [surfaceParameterMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_reverseSurfaceFlux epsilon anchor) hH, surfaceBase]
    change (∫⁻ parameters : SurfaceParameters d, W parameters
      ∂(volume : Measure (Velocity d)).prod
        ((volume : Measure ℝ).prod (definition73RadialContactMeasure d epsilon))) = _
    rw [lintegral_prod _ hW.aemeasurable]
    apply lintegral_congr
    intro u
    exact lintegral_prod _ (hW.comp measurable_prodMk_left).aemeasurable
  rw [native]
  calc
    _ = ∫⁻ u : Velocity d, ∫⁻ time : ℝ,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
              (omega : Velocity d)) 0) *
              H (u, (time, epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro time
      have radiusMeasurable : Measurable (fun radius : Velocity d =>
          W (u, (time, radius))) :=
        hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have radial := lintegral_definition73RadialContactMeasure epsilon
        radiusMeasurable
      simpa only [W, reverseSurfaceFlux_unitRadius he] using radial
    _ = ∫⁻ u : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
            (omega : Velocity d)) 0) *
            H (u, (time, epsilon • (omega : Velocity d)))
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro u
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.NativeContactSurfaceAngular
