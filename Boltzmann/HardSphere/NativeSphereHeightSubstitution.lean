module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exact native scalar substitution from sphere slope to height



Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed page 81,
the height calculation following (9.39). The scalar coordinate is
u / sqrt(1+u^2), the real specialization of Mathlib's actual unit-ball
homeomorphism, whose inverse is a / sqrt(1-a^2). Its image is the OPEN
interval (-1,1), so neither endpoint is inserted into the substitution.

The exact derivative and the one-dimensional native Lebesgue Jacobian
give (1+u^2)^(-d/2) du = (1-a^2)^((d-3)/2) da. The SAME test is retained.
Mathlib's nonnegative change-of-variables theorem permits even arbitrary
ENNReal tests, so no measurability, finiteness or integrability premise is
needed here. In particular, measurable tests with infinite integral and
dimension two are included. The scalar identity holds for every natural
d; it makes no sphere, prescribed-height trace or collision-source claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeSphereHeightSubstitution

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem slope_to_height_coordinates :
    Function.Injective (fun u : ℝ => u / Real.sqrt (1 + u ^ 2)) ∧
      (fun u : ℝ => u / Real.sqrt (1 + u ^ 2)) '' Set.univ = Set.Ioo (-1) 1 := by
  let e : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  have formula : (e : ℝ → ℝ) = fun u : ℝ => u / Real.sqrt (1 + u ^ 2) := by
    funext u
    change (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • u = u / Real.sqrt (1 + u ^ 2)
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · intro x y same
    apply e.injOn (show x ∈ e.source from Set.mem_univ x)
      (show y ∈ e.source from Set.mem_univ y)
    simpa only [formula] using same
  · have image := e.image_source_eq_target
    change (e : ℝ → ℝ) '' Set.univ = Metric.ball (0 : ℝ) 1 at image
    rw [formula] at image
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using image

private theorem slope_to_height_mul_rpow (u : ℝ) :
    u / Real.sqrt (1 + u ^ 2) = u * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow,
    Real.rpow_neg (by positivity : 0 ≤ 1 + u ^ 2)]

/-- The derivative of the literal slope-to-height coordinate is positive
and has the exact exponent -3/2, without an asymptotic approximation. -/
theorem hasDerivAt_slope_to_height (u : ℝ) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x ^ 2))
      ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) u := by
  have positive : 0 < 1 + u ^ 2 := by positivity
  have base : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have power := base.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl positive.ne')
  have product : HasDerivAt (fun x : ℝ => x * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))
      (1 * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) +
        u * ((2 * u) * (-(1 / 2 : ℝ)) * (1 + u ^ 2) ^ (-(1 / 2 : ℝ) - 1))) u :=
    (hasDerivAt_id u).mul power
  have shifted : (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + u ^ 2) * (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by
    calc
      _ = (1 + u ^ 2) ^ ((1 : ℝ) + (-(3 / 2 : ℝ))) := by norm_num
      _ = (1 + u ^ 2) ^ (1 : ℝ) * (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_add positive _ _
      _ = _ := by rw [Real.rpow_one]
  have coefficient :
      1 * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) +
        u * ((2 * u) * (-(1 / 2 : ℝ)) * (1 + u ^ 2) ^ (-(1 / 2 : ℝ) - 1)) =
      (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, shifted]
    ring
  have result := product.congr_deriv coefficient
  simpa only [← slope_to_height_mul_rpow] using result

private theorem height_complement (u : ℝ) :
    1 - (u / Real.sqrt (1 + u ^ 2)) ^ 2 = (1 + u ^ 2)⁻¹ := by
  have positive : 0 < 1 + u ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt positive.le]
  field_simp [positive.ne']
  ring

private theorem transformed_density (d : ℕ) (u : ℝ) :
    (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) *
      (1 - (u / Real.sqrt (1 + u ^ 2)) ^ 2) ^ (((d : ℝ) - 3) / 2) =
        (1 + u ^ 2) ^ (-((d : ℝ) / 2)) := by
  have positive : 0 < 1 + u ^ 2 := by positivity
  rw [height_complement, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add positive]
  congr 1
  ring

/-- Native real slope measure with density (1+u²)^(-d/2) becomes native
Lebesgue measure restricted to (-1,1), with the exact height density.
The theorem retains the SAME arbitrary ENNReal test, including infinity. -/
theorem lintegral_slope_eq_height (d : ℕ) (H : ℝ → ℝ≥0∞) :
    (∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) *
      H (u / Real.sqrt (1 + u ^ 2))) =
      ∫⁻ a : ℝ in Set.Ioo (-1) 1,
        ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) * H a := by
  have changeVariables := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun u : ℝ => u / Real.sqrt (1 + u ^ 2))
    (f' := fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 2 : ℝ)))
    (s := Set.univ) MeasurableSet.univ
    (fun u _ => (hasDerivAt_slope_to_height u).hasDerivWithinAt)
    slope_to_height_coordinates.1.injOn
    (fun a : ℝ => ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) * H a)
  rw [slope_to_height_coordinates.2, Measure.restrict_univ] at changeVariables
  refine Eq.trans ?_ changeVariables.symm
  apply lintegral_congr
  intro u
  have nonnegative : 0 ≤ (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  symm
  rw [abs_of_nonneg nonnegative, ← mul_assoc,
    ← ENNReal.ofReal_mul nonnegative, transformed_density]

end

end Boltzmann.HardSphere.NativeSphereHeightSubstitution
