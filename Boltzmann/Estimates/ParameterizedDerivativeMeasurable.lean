module

public import Boltzmann.Estimates.ParameterizedSpatialDerivative

/-!
# Joint measurability of a genuine spatial derivative field

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.17) and the differentiated-collision step after (A.10).
This is a conditional derivative-measurability prerequisite, not a proof of
everywhere spatial differentiability or of that differentiated equation.

The parameter carries ONLY a measurable space. Joint measurability of the
original real function and a genuine spatial derivative witness at every
point identify the SPECIFIED derivative field with the continuous Riesz
image of the proved measurable coordinate-quotient field. No continuity of
the derivative, velocity continuity, parameter topology, arbitrary derivative
selection, or assertion about nongenuine derivative values is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory

noncomputable section

/-- A specified genuine derivative field is jointly measurable when the
original function is jointly measurable, with no parameter topology or
derivative-continuity assumption. -/
theorem measurable_spatialDerivativeField_of_hasFDerivAt
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Position d × Ω → ℝ}
    {D : Position d × Ω → (Position d →L[ℝ] ℝ)}
    (hF : Measurable F)
    (hD : ∀ p : Position d × Ω,
      HasFDerivAt (fun x : Position d ↦ F (x, p.2)) (D p) p.1) :
    Measurable D := by
  have heq : D = fun p : Position d × Ω ↦
      (InnerProductSpace.toDual ℝ (Position d)) (parameterizedSpatialGradient F p) := by
    funext p
    have hgradient : parameterizedSpatialGradient F p =
        gradient (fun x : Position d ↦ F (x, p.2)) p.1 :=
      parameterizedSpatialGradient_eq_gradient_of_hasFDerivAt (hD p)
    rw [hgradient, toDual_gradient, (hD p).fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Position d)).continuous.measurable.comp
    (measurable_parameterizedSpatialGradient hF)

/-- The literal spatial Fréchet derivative is jointly measurable under
explicit genuine differentiability at every spatial/parameter point.
The hypothesis is not inferred from a totalized derivative value. -/
theorem measurable_fderiv_spatial_of_differentiableAt
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Position d × Ω → ℝ}
    (hF : Measurable F)
    (hdiff : ∀ p : Position d × Ω,
      DifferentiableAt ℝ (fun x : Position d ↦ F (x, p.2)) p.1) :
    Measurable (fun p : Position d × Ω ↦
      fderiv ℝ (fun x : Position d ↦ F (x, p.2)) p.1) :=
  measurable_spatialDerivativeField_of_hasFDerivAt hF
    (fun p ↦ (hdiff p).hasFDerivAt)

end

end Boltzmann.Estimates
