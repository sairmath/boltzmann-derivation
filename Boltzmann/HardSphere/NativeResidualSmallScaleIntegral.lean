module

public import Boltzmann.HardSphere.NativePositionResidualChangeVariables
public import Boltzmann.HardSphere.NativeResidualRealPowerSmallness
public import Boltzmann.HardSphere.NativePositionResidualJacobian

/-!
# The actual residual substitution at a uniform small scale


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed82,
the substitution following (9.45), with the lower bounds from (9.23).
A positive epsilon threshold depends only on dimension and the real
exponent, before all clocks, endpoints and native sphere variables.
The original signed residual is injective on the separated hemisphere
branch and its determinant is at least one half there, by the actual
two-point and derivative estimates. The native Euclidean Jacobian
formula therefore bounds the pullback of every nonnegative test by
twice its original integral. No test measurability or finiteness is used.

All sphere vectors remain on their native perpendicular unit spheres.
The two original endpoints, signed time difference and canonical normal
are retained. This is a genuine ordinary-volume substitution theorem;
it does not identify the physical fixed-boundary source or a Dirac fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeResidualSmallScaleIntegral

open MeasureTheory NativePositionResidualDerivative NativePositionResidualJacobian
open NativePositionResidualChangeVariables NativeResidualRealPowerSmallness
open scoped ENNReal

noncomputable section

/-- The paper's real separation scale gives a dimension/exponent-only
small parameter and a uniform actual residual pullback bound. -/
theorem exists_positive_scale_lintegral_nativeResidualMap_le
    (d : ℕ) (upsilon : ℝ) (hupsilon : upsilon < 1 / 2) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (n0 refF refG : CollisionNormal d) (timeF timeG : ℝ)
        (initial terminal : PhasePoint d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1),
        epsilon ^ upsilon ≤ |timeG - timeF| →
        let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
        let s := {v : Velocity d |
          epsilon ^ upsilon ≤ ‖v - initial.2‖ ∧
          epsilon ^ upsilon ≤ ‖terminal.2 - v‖ ∧
          inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
          inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0}
        ∀ Q : Velocity d → ℝ≥0∞,
          (∫⁻ v in s, Q (f v) ∂(volume : Measure (Velocity d))) ≤
            2 * ∫⁻ z, Q z ∂(volume : Measure (Velocity d)) := by
  obtain ⟨delta, deltaPositive, deltaSmall, determinant⟩ :=
    exists_positive_threshold_abs_det_nativeResidualMap_ge_half d
  obtain ⟨epsilon0, positive, atMostOne, coefficient⟩ :=
    exists_positive_threshold_clock_speed_coefficient_le upsilon hupsilon delta deltaPositive
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon epsilonPositive epsilonSmall n0 refF refG timeF timeG
    initial terminal thetaF thetaG clockLower
  let gamma : ℝ := epsilon ^ upsilon
  let uF : Velocity d := ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
  let uG : Velocity d := ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal uF uG
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧ gamma ≤ ‖terminal.2 - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0}
  change ∀ Q : Velocity d → ℝ≥0∞,
    (∫⁻ v in s, Q (f v) ∂(volume : Measure (Velocity d))) ≤
      2 * ∫⁻ z, Q z ∂(volume : Measure (Velocity d))
  have gammaPositive : 0 < gamma := Real.rpow_pos_of_pos epsilonPositive upsilon
  have unitF : ‖uF‖ = 1 := by
    change ‖(thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaF
  have unitG : ‖uG‖ = 1 := by
    change ‖(thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaG
  have small : |epsilon / (timeG - timeF)| *
      (16 * ‖uF‖ / gamma + 16 * ‖uG‖ / gamma) < 1 := by
    rw [unitF, unitG, mul_one]
    exact (coefficient epsilon epsilonPositive epsilonSmall (timeG - timeF)
      gamma gamma clockLower le_rfl le_rfl).trans_lt (lt_of_le_of_lt deltaSmall (by norm_num))
  obtain ⟨measurableBranch, _, changeVariables⟩ :=
    measurableSet_and_lintegral_image_nativeResidualMap_separated_branch
      n0 refF refG epsilon timeF timeG initial terminal uF uG gammaPositive small
  have determinantLower : ∀ v ∈ s, (1 / 2 : ℝ) ≤ |(fderiv ℝ f v).det| := by
    intro v hv
    exact determinant n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG v
      (norm_pos_iff.mp (gammaPositive.trans_le hv.1))
      (norm_pos_iff.mp (gammaPositive.trans_le hv.2.1)) hv.2.2.1 hv.2.2.2
      (coefficient epsilon epsilonPositive epsilonSmall (timeG - timeF)
        ‖v - initial.2‖ ‖terminal.2 - v‖ clockLower hv.1 hv.2.1)
  intro Q
  calc
    (∫⁻ v in s, Q (f v) ∂(volume : Measure (Velocity d))) ≤
        ∫⁻ v in s, (2 : ℝ≥0∞) * (ENNReal.ofReal |(fderiv ℝ f v).det| * Q (f v))
          ∂(volume : Measure (Velocity d)) := by
      apply setLIntegral_mono' measurableBranch
      intro v hv
      have realBound : (1 : ℝ) ≤ 2 * |(fderiv ℝ f v).det| := by
        linarith [determinantLower v hv]
      have ennBound : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal |(fderiv ℝ f v).det| := by
        simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal realBound
      simpa only [one_mul, mul_assoc] using mul_le_mul_left ennBound (Q (f v))
    _ = 2 * ∫⁻ v in s, ENNReal.ofReal |(fderiv ℝ f v).det| * Q (f v)
          ∂(volume : Measure (Velocity d)) :=
      lintegral_const_mul' 2 _ (by norm_num)
    _ = 2 * ∫⁻ z in f '' s, Q z ∂(volume : Measure (Velocity d)) := by
      rw [← changeVariables Q]
    _ ≤ 2 * ∫⁻ z, Q z ∂(volume : Measure (Velocity d)) :=
      mul_le_mul_right (setLIntegral_le_lintegral (f '' s) Q) 2

end

end Boltzmann.HardSphere.NativeResidualSmallScaleIntegral
