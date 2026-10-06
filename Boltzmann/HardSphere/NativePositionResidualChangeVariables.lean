module

public import Boltzmann.HardSphere.NativePositionResidualInjectivity
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual change of variables on a separated residual branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed page 82, the substitution following (9.45). The domain is
exactly the two relative-speed lower bounds and the two fixed-reference
hemispheres used by the actual injectivity theorem. Its measurability
comes from the four continuous inequalities. Positive speed separation
gives the nonzero displacements needed for genuine local smoothness.

The original residual map, signed clocks, endpoints and frame vectors
are unchanged. Its already-derived two-point bound supplies injectivity;
no path condition or nonsingular-derivative inference is substituted.
The change-of-variables formula uses native Euclidean velocity volume
and the actual full Frechet derivative. It permits any ENNReal test,
including infinite or nonmeasurable tests, as does the underlying exact
measurable-embedding theorem. No physical fixed-boundary source, RN
density, prescribed residual fiber or Dirac identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositionResidualChangeVariables

open MeasureTheory NativePositionResidualDerivative NativePositionResidualInjectivity
open scoped ENNReal

noncomputable section

/-- The actual separated residual branch and its image are measurable,
and native velocity volume satisfies the exact Jacobian formula there.
No regularity or finiteness hypothesis is imposed on the test. -/
theorem measurableSet_and_lintegral_image_nativeResidualMap_separated_branch
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG : Velocity d)
    {gamma : ℝ} (positive : 0 < gamma)
    (small : |epsilon / (timeG - timeF)| *
      (16 * ‖thetaF‖ / gamma + 16 * ‖thetaG‖ / gamma) < 1) :
    let f := nativeResidualMap n0 refF refG epsilon timeF timeG
      initial terminal thetaF thetaG
    let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧ gamma ≤ ‖terminal.2 - v‖ ∧
      inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
      inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0}
    MeasurableSet s ∧ MeasurableSet (f '' s) ∧
      ∀ Q : Velocity d → ℝ≥0∞,
        (∫⁻ z in f '' s, Q z ∂(volume : Measure (Velocity d))) =
          ∫⁻ v in s, ENNReal.ofReal |(fderiv ℝ f v).det| * Q (f v)
            ∂(volume : Measure (Velocity d)) := by
  let f := nativeResidualMap n0 refF refG epsilon timeF timeG
    initial terminal thetaF thetaG
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧ gamma ≤ ‖terminal.2 - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0}
  change MeasurableSet s ∧ MeasurableSet (f '' s) ∧
    ∀ Q : Velocity d → ℝ≥0∞,
      (∫⁻ z in f '' s, Q z ∂(volume : Measure (Velocity d))) =
        ∫⁻ v in s, ENNReal.ofReal |(fderiv ℝ f v).det| * Q (f v)
          ∂(volume : Measure (Velocity d))
  have firstSpeed : IsClosed {v : Velocity d | gamma ≤ ‖v - initial.2‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have secondSpeed : IsClosed {v : Velocity d | gamma ≤ ‖terminal.2 - v‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have firstHemisphere :
      IsClosed {v : Velocity d | inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have secondHemisphere :
      IsClosed {v : Velocity d | inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_const.sub continuous_id)) continuous_const
  have measurableBranch : MeasurableSet s :=
    (firstSpeed.inter (secondSpeed.inter (firstHemisphere.inter secondHemisphere))).measurableSet
  have derivative : ∀ v ∈ s, HasFDerivWithinAt f (fderiv ℝ f v) s v := by
    intro v hv
    have hF : v - initial.2 ≠ 0 := norm_pos_iff.mp (positive.trans_le hv.1)
    have hG : terminal.2 - v ≠ 0 := norm_pos_iff.mp (positive.trans_le hv.2.1)
    have smooth := contDiffAt_nativeResidualMap n0 refF refG epsilon timeF timeG
      initial terminal thetaF thetaG v hF hG hv.2.2.1 hv.2.2.2
    exact (smooth.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have injective : Set.InjOn f s :=
    injOn_nativeResidualMap_separated_branch n0 refF refG epsilon timeF timeG
      initial terminal thetaF thetaG positive small
  refine ⟨measurableBranch,
    measurable_image_of_fderivWithin measurableBranch derivative injective, ?_⟩
  intro Q
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Velocity d)) measurableBranch derivative injective Q

end

end Boltzmann.HardSphere.NativePositionResidualChangeVariables
