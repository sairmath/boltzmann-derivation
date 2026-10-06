module

public import Boltzmann.Estimates.CollisionGainSpatialDerivative
public import Boltzmann.Estimates.CollisionLossFrequencySpatialDerivative
public import Boltzmann.Kinetic.CollisionJointMeasurable

/-!
# Parameterized physical gain and frequency derivatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equations (1.13)--(1.14) and the differentiated collision
argument after (A.10). The actual positive kernel and full unnormalized
sphere-times-partner measure are retained throughout.

An arbitrary measurable parameter needs neither a topology nor a measure.
Joint density and specified derivative measurability imply measurability
of the actual frequency and literal CLM derivative integrals. Bare
measurability of a totalized Bochner integral does NOT imply integrability
or identify it as a derivative. The final two theorems use genuine
everywhere spatial derivatives and Gaussian bounds to derive those
facts through the existing separate physical gain and frequency results,
then integrate their exact two-term and linear Gaussian envelopes.

No derivative continuity, velocity continuity, time iteration, evolved
everywhere differentiability, or full (A.5) is asserted. The density and
derivative Gaussian hypotheses remain explicit generic input data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Boltzmann.HardSphere MeasureTheory
open scoped ENNReal

noncomputable section

namespace Boltzmann.Kinetic

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

/-- The actual frequency is jointly measurable in any measurable family
parameter and the entire phase point, without finiteness assumptions. -/
theorem measurable_collisionLossFrequency_with_parameter
    {q : α → NonnegativePhaseDensity d}
    (hq : Measurable (fun p : α × PhasePoint d ↦ q p.1 p.2)) :
    Measurable (fun p : α × PhasePoint d ↦ collisionLossFrequency (q p.1) p.2.1 p.2.2) := by
  have hk : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      collisionKernelENNReal p.1.2.2 p.2.1 p.2.2) := by
    unfold collisionKernelENNReal collisionKernel collisionCoefficient
    fun_prop
  have hin : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, p.2.1))) := by fun_prop
  have hjoint := hk.mul (hq.comp hin)
  have hproduct : Measurable (fun p : α × PhasePoint d ↦
      ∫⁻ u : Velocity d × CollisionNormal d,
        collisionKernelENNReal p.2.2 u.1 u.2 * q p.1 (p.2.1, u.1)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) :=
    hjoint.lintegral_prod_right'
  convert hproduct using 1
  funext p
  exact (lintegral_prod _ (hjoint.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

end Boltzmann.Kinetic

namespace Boltzmann.Estimates

open Boltzmann.Kinetic

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

/-- Jointly measurable specified fields give a jointly measurable literal
gain CLM integral. This statement alone does not assert integrability. -/
theorem measurable_collisionGainSpatialDerivativeIntegral_with_parameter
    {q : α → NonnegativePhaseDensity d}
    {D : α → PhasePoint d → Position d →L[ℝ] ℝ}
    (hq : Measurable (fun p : α × PhasePoint d ↦ q p.1 p.2))
    (hD : Measurable (fun p : α × PhasePoint d ↦ D p.1 p.2)) :
    Measurable (fun p : α × PhasePoint d ↦
      ∫ u : Velocity d × CollisionNormal d,
        collisionGainSpatialDerivativeIntegrand (q p.1) (D p.1) p.2.1 p.2.2 u.1 u.2
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) := by
  have hk : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      collisionKernel p.1.2.2 p.2.1 p.2.2) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, postVelocity p.1.2.2 p.2.1 p.2.2))) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, postPartnerVelocity p.1.2.2 p.2.1 p.2.2))) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  have hjoint : Measurable
      (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
        collisionGainSpatialDerivativeIntegrand (q p.1.1) (D p.1.1)
          p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
    hk.smul (((hq.comp hfirst).ennreal_toReal.smul (hD.comp hsecond)).add
      ((hq.comp hsecond).ennreal_toReal.smul (hD.comp hfirst)))
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- The corresponding actual frequency CLM integral needs only the
specified derivative field to be jointly measurable. -/
theorem measurable_collisionLossFrequencySpatialDerivativeIntegral_with_parameter
    {D : α → PhasePoint d → Position d →L[ℝ] ℝ}
    (hD : Measurable (fun p : α × PhasePoint d ↦ D p.1 p.2)) :
    Measurable (fun p : α × PhasePoint d ↦
      ∫ u : Velocity d × CollisionNormal d,
        collisionLossFrequencySpatialDerivativeIntegrand (D p.1) p.2.1 p.2.2 u.1 u.2
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) := by
  have hk : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      collisionKernel p.1.2.2 p.2.1 p.2.2) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  have hin : Measurable (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, p.2.1))) := by fun_prop
  have hjoint : Measurable
      (fun p : (α × PhasePoint d) × (Velocity d × CollisionNormal d) ↦
        collisionLossFrequencySpatialDerivativeIntegrand (D p.1.1)
          p.1.2.1 p.1.2.2 p.2.1 p.2.2) := hk.smul (hD.comp hin)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- The genuine physical gain derivative obeys its integrated exact
two-term Gaussian envelope. Physical finiteness and both integrabilities
are supplied by the separate gain differentiation theorem first. -/
theorem hasFDerivAt_collisionGain_and_norm_le_of_gaussian_spatial_derivative
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hq : Measurable q) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (q (y, z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    HasFDerivAt (fun y : Position d ↦ (collisionGain q y v).toReal)
        (∫ u : Velocity d × CollisionNormal d,
          collisionGainSpatialDerivativeIntegrand q D x v u.1 u.2 ∂μ) x ∧
      ‖∫ u : Velocity d × CollisionNormal d,
          collisionGainSpatialDerivativeIntegrand q D x v u.1 u.2 ∂μ‖ ≤
        (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
          ∫ u : Velocity d × CollisionNormal d,
            collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2) ∂μ := by
  dsimp only
  have hphysical := hasFDerivAt_collisionGain_of_gaussian_spatial_derivative
    hq hb hA hB source hD derivativeBound x v
  refine ⟨hphysical.2.2.2, ?_⟩
  calc
    _ ≤ ∫ u : Velocity d × CollisionNormal d,
        (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
          (collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2))
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
      norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
        (Filter.Eventually.of_forall fun u ↦
          norm_collisionGainSpatialDerivativeIntegrand_le_gaussian
            hA hB source derivativeBound x v u.1 u.2)
    _ = _ := integral_const_mul _ _

/-- The genuine physical frequency derivative obeys the integrated
linear Gaussian envelope, with no incoming density factor. -/
theorem hasFDerivAt_collisionLossFrequency_and_norm_le_of_gaussian_spatial_derivative
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hq : Measurable q) (hb : 0 < b)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (q (y, z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    HasFDerivAt (fun y : Position d ↦ (collisionLossFrequency q y v).toReal)
        (∫ u : Velocity d × CollisionNormal d,
          collisionLossFrequencySpatialDerivativeIntegrand D x v u.1 u.2 ∂μ) x ∧
      ‖∫ u : Velocity d × CollisionNormal d,
          collisionLossFrequencySpatialDerivativeIntegrand D x v u.1 u.2 ∂μ‖ ≤
        B * ∫ u : Velocity d × CollisionNormal d,
          collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2) ∂μ := by
  dsimp only
  have hphysical := hasFDerivAt_collisionLossFrequency_of_gaussian_spatial_derivative
    hq hb source hD derivativeBound x v
  refine ⟨hphysical.2.2.2, ?_⟩
  calc
    _ ≤ ∫ u : Velocity d × CollisionNormal d,
        B * (collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2))
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
      norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul B)
        (Filter.Eventually.of_forall fun u ↦
          norm_collisionLossFrequencySpatialDerivativeIntegrand_le_gaussian derivativeBound x v u.1 u.2)
    _ = _ := integral_const_mul _ _

end Boltzmann.Estimates

end
