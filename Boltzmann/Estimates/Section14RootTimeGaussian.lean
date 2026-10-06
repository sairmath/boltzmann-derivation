module

public import Boltzmann.Estimates.Section14RootGaussianIntegrable
public import Boltzmann.Estimates.GaussianCollisionTimeIntegral

/-! # Proposition 14.4: the existing Gaussian time estimate in original root coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The existing Gaussian collision-time estimate, in exactly the root
clock/full-sphere/partner measure used by the actual tree equation.
Integrability is produced before Fubini. Consumer: Gaussian-weighted
comparison of that actual series with the prescribed solution in P14.4,
then P6.1/Theorem1; no new collision kernel is introduced. -/
theorem section14_root_timeGaussian_integrable_and_bound {d : ℕ} {b c time : ℝ}
    (positive : 0 < b) (decay : 0 < c) (timeNonnegative : 0 ≤ time) (velocity : Velocity d) :
    let integrand := fun parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      if parameters.1 ∈ Set.Ioo 0 time then
        Real.exp (-(c * (time - parameters.1)) * ‖velocity‖ ^ 2) *
          (collisionKernel velocity parameters.2.2 parameters.2.1 * Real.exp (-b * ‖parameters.2.2‖ ^ 2))
      else 0
    let mu := (volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))
    Integrable integrand mu ∧
      (∫ parameters, integrand parameters ∂mu) ≤
        (Estimates.collisionLocalizationMass (b / 2) d).toReal *
          (2 * Real.sqrt time / Real.sqrt c + (1 + 2 / b) * time) := by
  intro integrand mu
  let clock := (Set.Ioo 0 time).indicator (fun s : ℝ => Real.exp (-(c * (time - s)) * ‖velocity‖ ^ 2))
  let angular := fun p : HardSphere.CollisionNormal d × Velocity d =>
    collisionKernel velocity p.2 p.1 * Real.exp (-b * ‖p.2‖ ^ 2)
  let J := ∫ p : Velocity d × HardSphere.CollisionNormal d,
    collisionKernel velocity p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
      ∂((volume : Measure (Velocity d)).prod (HardSphere.collisionSphereMeasure d))
  have clockIntegrable : Integrable clock volume := by
    have continuous : Continuous (fun s : ℝ => Real.exp (-(c * (time - s)) * ‖velocity‖ ^ 2)) := by fun_prop
    exact (continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have angularIntegrable : Integrable angular ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) :=
    (integrable_collisionKernel_mul_gaussian positive velocity).swap
  have source : integrand = fun parameters => clock parameters.1 * angular parameters.2 := by
    funext parameters
    by_cases member : parameters.1 ∈ Set.Ioo 0 time
    · simp only [integrand, clock, angular, ite_eq_left member, Set.indicator_of_mem member]
    · simp only [integrand, clock, ite_eq_right member, Set.indicator_of_notMem member, zero_mul]
  have integrable : Integrable integrand mu := by
    rw [source]
    exact clockIntegrable.mul_prod angularIntegrable
  refine ⟨integrable, ?_⟩
  have moment : (∫ p, angular p ∂((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) = J :=
    integral_prod_swap (fun p : Velocity d × HardSphere.CollisionNormal d =>
      collisionKernel velocity p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have integralRead : (∫ parameters, integrand parameters ∂mu) =
      ∫ s in (0 : ℝ)..time, Real.exp (-(c * (time - s)) * ‖velocity‖ ^ 2) * J := by
    rw [source, integral_prod_mul, moment, ← integral_mul_const]
    calc
      _ = ∫ s, (Set.Ioo 0 time).indicator
          (fun s : ℝ => Real.exp (-(c * (time - s)) * ‖velocity‖ ^ 2) * J) s := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro s
        by_cases member : s ∈ Set.Ioo 0 time <;> simp [clock, member]
      _ = _ := by rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le timeNonnegative]
  rw [integralRead]
  exact integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt positive decay timeNonnegative velocity

end
end Boltzmann.Molecule
