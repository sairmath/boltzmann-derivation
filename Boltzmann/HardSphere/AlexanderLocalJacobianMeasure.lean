module

public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A general unit-Jacobian measure kernel

These are finite-dimensional change-of-variables lemmas, not a hard-sphere
regularity certificate and not a completed Alexander theorem. They expose
the actual derivative, injectivity, source carrier and image carrier needed
for a later application. A geometric proof must still construct every one
of those facts for the original flow.

The base measure below is an ambient additive Haar measure. In a hard-sphere
application it is configuration `volume`, not volume already restricted to
the nonoverlap domain. Restriction to a source or target carrier occurs
inside each displayed conclusion. No finite total measure is required.

The null-measurable Jacobian theorem proves the pushforward formula directly;
no independently measurable collision-word partition or selection map is
an input. The conclusion is almost-everywhere measurability and measure
equality, not Borel measurability of an arbitrary null-modified representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- For an actual unit-absolute-Jacobian map on a null-measurable source,
the ambient Haar measure restricted to that source maps to the ambient
Haar measure restricted to its actual image. Neither source injectivity
nor the derivative is inferred from a countable branch cover. -/
theorem aemeasurable_map_restrict_eq_image_of_unitJacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {s : Set E} {f : E → E} {L : E → E →L[ℝ] E}
    (source : NullMeasurableSet s μ)
    (derivative : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (injective : Set.InjOn f s)
    (unitJacobian : ∀ x ∈ s, |(L x).det| = 1) :
    AEMeasurable f (μ.restrict s) ∧
      Measure.map f (μ.restrict s) = μ.restrict (f '' s) := by
  have measurable : AEMeasurable f (μ.restrict s) :=
    ContinuousOn.aemeasurable₀
      (fun x hx => (derivative x hx).differentiableWithinAt.continuousWithinAt) source
  have density : (fun x => ENNReal.ofReal |(L x).det|) =ᵐ[μ.restrict s] 1 := by
    filter_upwards [ae_restrict_mem₀ source] with x hx
    change ENNReal.ofReal |(L x).det| = 1
    rw [unitJacobian x hx, ENNReal.ofReal_one]
  have changeOfVariables :=
    map_withDensity_abs_det_fderiv_eq_addHaar μ source derivative injective
  rw [withDensity_congr_ae density, withDensity_one] at changeOfVariables
  exact ⟨measurable, changeOfVariables⟩

/-- If both the source and its actual image agree almost everywhere with
the displayed carrier, unit-Jacobian change of variables preserves Haar
measure on that carrier. This general lemma leaves the image-conullness
and injectivity obligations explicit; it does not manufacture them for
any physical flow. -/
theorem aemeasurable_map_restrict_eq_of_conull_unitJacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {s carrier : Set E} {f : E → E} {L : E → E →L[ℝ] E}
    (source : NullMeasurableSet s μ)
    (source_conull : s =ᵐ[μ] carrier)
    (image_conull : f '' s =ᵐ[μ] carrier)
    (derivative : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (injective : Set.InjOn f s)
    (unitJacobian : ∀ x ∈ s, |(L x).det| = 1) :
    AEMeasurable f (μ.restrict carrier) ∧
      Measure.map f (μ.restrict carrier) = μ.restrict carrier := by
  obtain ⟨measurable, changeOfVariables⟩ :=
    aemeasurable_map_restrict_eq_image_of_unitJacobian μ source derivative injective unitJacobian
  have sourceMeasure : μ.restrict s = μ.restrict carrier :=
    Measure.restrict_congr_set source_conull
  have imageMeasure : μ.restrict (f '' s) = μ.restrict carrier :=
    Measure.restrict_congr_set image_conull
  rw [sourceMeasure] at measurable
  rw [sourceMeasure, imageMeasure] at changeOfVariables
  exact ⟨measurable, changeOfVariables⟩

end Boltzmann.HardSphere
