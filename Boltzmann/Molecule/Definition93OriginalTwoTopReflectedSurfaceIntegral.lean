module

public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedDecoder
public import Boltzmann.HardSphere.SphereReflection
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The independent top surface in reflected local coordinates

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the local surface-coordinate step toward (9.26).

Expand the independently defined surfaceParameterMeasure through its actual
density and native product base. Negate the complementary velocity and real
time, use the existing radial contact formula, and negate the unit normal
by its proved native sphere-measure preservation. The SAME measurable test
is evaluated at (-v2, (-s, -epsilon * omega)); its values may be infinite.
The exact incoming negative flux and one epsilon^(d-1) factor remain.

Only the local flux cancellation uses positive epsilon. All dimensions,
including zero, are retained. No source identity, integrability, original
time-domain invariance, global reversal, normalization or analytic gain is
assumed or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopReflectedSurfaceIntegral

open MeasureTheory FixedTopContactSurface OriginalTwoTopReflectedDecoder
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact local reflected coordinates of the independently constructed
surface law, with native velocity/time volumes and unnormalized sphere. -/
theorem lintegral_surfaceParameterMeasure_eq_reflected
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    {H : SurfaceParameters d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪-anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
            H (-v₂, (-s, -epsilon • (omega : Velocity d)))
          ∂HardSphere.collisionSphereMeasure d := by
  letI : IsFiniteMeasure (definition73RadialContactMeasure d epsilon) :=
    ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩
  let W : SurfaceParameters d → ℝ≥0∞ := fun parameters =>
    reverseSurfaceFlux epsilon anchor parameters * H parameters
  have hW : Measurable W := (measurable_reverseSurfaceFlux epsilon anchor).mul hH
  have native :
      (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) =
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Velocity d,
          W (velocity, (time, radius)) ∂definition73RadialContactMeasure d epsilon := by
    rw [surfaceParameterMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_reverseSurfaceFlux epsilon anchor) hH, surfaceBase]
    change (∫⁻ parameters : SurfaceParameters d, W parameters
      ∂(volume : Measure (Velocity d)).prod
        ((volume : Measure ℝ).prod (definition73RadialContactMeasure d epsilon))) = _
    rw [lintegral_prod _ hW.aemeasurable]
    apply lintegral_congr
    intro velocity
    exact lintegral_prod _ (hW.comp measurable_prodMk_left).aemeasurable
  have radiusMeasurable (v₂ : Velocity d) (s : ℝ) :
      Measurable (fun radius : Velocity d => W (-v₂, (-s, radius))) :=
    hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have sphereMeasurable (v₂ : Velocity d) (s : ℝ) : Measurable
      (fun omega : HardSphere.CollisionNormal d =>
        W (-v₂, (-s, epsilon • (omega : Velocity d)))) :=
    (radiusMeasurable v₂ s).comp (by fun_prop)
  have reflected (v₂ : Velocity d) (s : ℝ) (omega : HardSphere.CollisionNormal d) :
      W (-v₂, (-s, epsilon • (HardSphere.collisionNormalNeg omega : Velocity d))) =
        ENNReal.ofReal (-min (⟪-anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          H (-v₂, (-s, -epsilon • (omega : Velocity d))) := by
    have radius : epsilon • (HardSphere.collisionNormalNeg omega : Velocity d) =
        -epsilon • (omega : Velocity d) := by
      change epsilon • (-(omega : Velocity d)) = -epsilon • (omega : Velocity d)
      rw [smul_neg, neg_smul]
    dsimp only [W]
    rw [radius, reverseSurfaceFlux_first_reflected he anchor s omega v₂]
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Velocity d,
        W (velocity, (time, radius)) ∂definition73RadialContactMeasure d epsilon := native
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Velocity d,
        W (-v₂, (time, radius)) ∂definition73RadialContactMeasure d epsilon :=
      (lintegral_neg_eq_self (μ := (volume : Measure (Velocity d)))
        (fun velocity : Velocity d => ∫⁻ time : ℝ, ∫⁻ radius : Velocity d,
          W (velocity, (time, radius)) ∂definition73RadialContactMeasure d epsilon)).symm
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ radius : Velocity d,
        W (-v₂, (-s, radius)) ∂definition73RadialContactMeasure d epsilon := by
      apply lintegral_congr
      intro v₂
      exact (lintegral_neg_eq_self (μ := (volume : Measure ℝ))
        (fun time : ℝ => ∫⁻ radius : Velocity d,
          W (-v₂, (time, radius)) ∂definition73RadialContactMeasure d epsilon)).symm
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            W (-v₂, (-s, epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro v₂
      apply lintegral_congr
      intro s
      exact lintegral_definition73RadialContactMeasure epsilon (radiusMeasurable v₂ s)
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            W (-v₂, (-s, epsilon • (HardSphere.collisionNormalNeg omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro v₂
      apply lintegral_congr
      intro s
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      exact (HardSphere.measurePreserving_collisionNormalNeg.lintegral_comp
        (sphereMeasurable v₂ s)).symm
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (-min (⟪-anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              H (-v₂, (-s, -epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro v₂
      apply lintegral_congr
      intro s
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      exact lintegral_congr (reflected v₂ s)
    _ = ∫⁻ v₂ : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (-min (⟪-anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              H (-v₂, (-s, -epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro v₂
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.OriginalTwoTopReflectedSurfaceIntegral
