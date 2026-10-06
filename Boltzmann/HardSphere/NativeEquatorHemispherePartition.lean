module

public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.HardSphere.ActualOutputNormal
public import Boltzmann.HardSphere.SphereReflection

/-!
# Exact native equator transport on two fixed hemisphere branches


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed82,
the fixed-reference sphere substitution between (9.44) and (9.45).
The actual native equator integral is transported by the already proved
native perpendicular-sphere measure equivalence. Splitting the ordinary
displacement variable into two measurable halfspaces permits the two
fixed references nref and -nref. Each branch preserves the SAME paired
test and its actual inverse displacement norm, including infinite tests.

This exact partition precedes the local calculus argument; a globally
smooth choice of frames is not assumed. References depend on neither a
prescribed terminal position nor a conditional-measure representative.
The native dimension-two sphere atoms are retained. No source law,
Jacobian bound, fixed-boundary density or unrestricted Delta is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeEquatorHemispherePartition

open MeasureTheory MeasurableNormalReflection NativePerpendicularSphereProfile
open ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Exact native transport to any fixed reference sphere, for the same
ambient test. No regularity or finiteness of the test is needed. -/
theorem lintegral_nativeEquator_eq_fixedReference
    {d : ℕ} (n0 nref : CollisionNormal d) (X : Velocity d)
    (F : Velocity d → ℝ≥0∞) :
    (∫⁻ theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) 1,
      F ((theta : (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) :
        Velocity d)
      ∂((volume : Measure
        (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ).toSphere)) =
    ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1,
      F (normalReflection nref (outputNormal n0 0 X)
        ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d))
      ∂((volume : Measure (Submodule.span ℝ {(nref : Velocity d)})ᗮ).toSphere) := by
  exact MeasurePreserving.lintegral_map_equiv
    (fun theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) 1 =>
      F ((theta : (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) :
        Velocity d))
    (perpendicularSphereReflection nref (outputNormal n0 0 X))
    (measurePreserving_perpendicularSphereReflection nref (outputNormal n0 0 X))

/-- The complementary halfspace uses the opposite fixed reference and
therefore satisfies the same closed opposite-hemisphere condition. -/
theorem inner_negReference_nonpos_of_not_nonpos
    {d : ℕ} (n0 : CollisionNormal d) (X : Velocity d)
    (hX : ¬ inner ℝ (n0 : Velocity d) X ≤ 0) :
    inner ℝ (collisionNormalNeg n0 : Velocity d) X ≤ 0 := by
  change inner ℝ (-(n0 : Velocity d)) X ≤ 0
  rw [inner_neg_left]
  linarith

/-- Two genuine fixed-reference branches for the original inverse-norm
weighted native equator profile; the halfspace boundary belongs only to
the first branch, so nothing is dropped or counted twice. -/
theorem lintegral_nativeEquator_eq_two_fixed_hemispheres
    {d : ℕ} (n0 : CollisionNormal d) (Q : Velocity d × Velocity d → ℝ≥0∞) :
    (∫⁻ X : Velocity d, ENNReal.ofReal (‖X‖⁻¹) *
      (∫⁻ theta : Metric.sphere
          (0 : (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) 1,
        Q (X, ((theta :
          (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ) : Velocity d))
        ∂((volume : Measure
          (Submodule.span ℝ {(outputNormal n0 0 X : Velocity d)})ᗮ).toSphere))) =
      (∫⁻ X in {X : Velocity d | inner ℝ (n0 : Velocity d) X ≤ 0},
        ENNReal.ofReal (‖X‖⁻¹) *
          (∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) 1,
            Q (X, normalReflection n0 (outputNormal n0 0 X)
              ((theta : (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) : Velocity d))
            ∂((volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere))) +
      (∫⁻ X in {X : Velocity d | inner ℝ (n0 : Velocity d) X ≤ 0}ᶜ,
        ENNReal.ofReal (‖X‖⁻¹) *
          (∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(collisionNormalNeg n0 : Velocity d)})ᗮ) 1,
            Q (X, normalReflection (collisionNormalNeg n0) (outputNormal n0 0 X)
              ((theta : (Submodule.span ℝ
                {(collisionNormalNeg n0 : Velocity d)})ᗮ) : Velocity d))
            ∂((volume : Measure
              (Submodule.span ℝ {(collisionNormalNeg n0 : Velocity d)})ᗮ).toSphere))) := by
  have halfspace : MeasurableSet {X : Velocity d | inner ℝ (n0 : Velocity d) X ≤ 0} :=
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [← lintegral_add_compl _ halfspace]
  congr 1
  · apply lintegral_congr
    intro X
    congr 1
    exact lintegral_nativeEquator_eq_fixedReference n0 n0 X (fun theta => Q (X, theta))
  · apply lintegral_congr
    intro X
    congr 1
    exact lintegral_nativeEquator_eq_fixedReference n0 (collisionNormalNeg n0) X
      (fun theta => Q (X, theta))

end

end Boltzmann.HardSphere.NativeEquatorHemispherePartition
