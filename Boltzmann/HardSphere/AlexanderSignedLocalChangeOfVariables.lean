module

public import Boltzmann.HardSphere.AlexanderSignedTransfer
public import Boltzmann.HardSphere.AlexanderLocalJacobianMeasure

/-!
# Signed local fiber sums and actual unit-Jacobian change of variables

This analytic kernel retains the actual source, map, differential and
injectivity. It is not a substitute for constructing a physical partition.
The physical E chronology theorems can later supply its geometric inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory MeasureTheory.Measure Set

/-- A signed sum over every preimage in an explicitly restricted source. -/
def localPhaseFiberSumReal {X Y : Type*} (H : X → Y) (s : Set X)
    (f : X → ℝ) (y : Y) : ℝ :=
  ∑' x : {x : X // x ∈ s ∧ H x = y}, f x.1

/-- Injectivity on the source identifies the single actual local preimage. -/
theorem localPhaseFiberSumReal_apply_of_injOn
    {X Y : Type*} {H : X → Y} {s : Set X} (injective : InjOn H s)
    (f : X → ℝ) {x : X} (member : x ∈ s) :
    localPhaseFiberSumReal H s f (H x) = f x := by
  unfold localPhaseFiberSumReal
  rw [tsum_eq_single (⟨x, member, rfl⟩ : {z : X // z ∈ s ∧ H z = H x})]
  intro z different
  exact False.elim (different (Subtype.ext (injective z.2.1 member z.2.2)))

/-- Outside the actual image, the local preimage carrier is empty. -/
theorem localPhaseFiberSumReal_eq_zero_of_notMem_image
    {X Y : Type*} {H : X → Y} {s : Set X} (f : X → ℝ) {y : Y}
    (outside : y ∉ H '' s) : localPhaseFiberSumReal H s f y = 0 := by
  have empty : IsEmpty {x : X // x ∈ s ∧ H x = y} :=
    ⟨fun x => outside ⟨x.1, x.2.1, x.2.2⟩⟩
  exact tsum_empty

/-- A local signed all-preimage sum is supported on the actual image. -/
theorem localPhaseFiberSumReal_indicator_image
    {X Y : Type*} (H : X → Y) (s : Set X) (f : X → ℝ) :
    (H '' s).indicator (localPhaseFiberSumReal H s f) = localPhaseFiberSumReal H s f := by
  classical
  funext y
  by_cases member : y ∈ H '' s
  · exact Set.indicator_of_mem member _
  · rw [Set.indicator_of_notMem member, localPhaseFiberSumReal_eq_zero_of_notMem_image f member]

/-- Actual unit-Jacobian change of variables proves local signed
integrability and the exact integral formula; the true source is explicit. -/
theorem integrable_integral_localPhaseFiberSumReal_of_unitJacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {s : Set E} {H : E → E} {L : E → E →L[ℝ] E}
    (source : MeasurableSet s)
    (derivative : ∀ x ∈ s, HasFDerivWithinAt H (L x) s x)
    (injective : InjOn H s) (unitJacobian : ∀ x ∈ s, |(L x).det| = 1)
    (f : E → ℝ) (integrable : IntegrableOn f s μ) :
    Integrable (localPhaseFiberSumReal H s f) μ ∧
      (∫ y, localPhaseFiberSumReal H s f y ∂μ) = ∫ x in s, f x ∂μ := by
  have imageMeasurable := measurable_image_of_fderivWithin source derivative injective
  have equality : EqOn (fun x => |(L x).det| • localPhaseFiberSumReal H s f (H x)) f s := by
    intro x member
    change |(L x).det| • localPhaseFiberSumReal H s f (H x) = f x
    rw [unitJacobian x member, one_smul, localPhaseFiberSumReal_apply_of_injOn injective f member]
  have localIntegrable : IntegrableOn (localPhaseFiberSumReal H s f) (H '' s) μ :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ source derivative injective _).mpr
      (integrable.congr_fun equality.symm source)
  have globalIntegrable := localIntegrable.integrable_indicator imageMeasurable
  rw [localPhaseFiberSumReal_indicator_image] at globalIntegrable
  refine ⟨globalIntegrable, ?_⟩
  calc
    (∫ y, localPhaseFiberSumReal H s f y ∂μ) =
        ∫ y in H '' s, localPhaseFiberSumReal H s f y ∂μ := by
          rw [← integral_indicator imageMeasurable, localPhaseFiberSumReal_indicator_image]
    _ = ∫ x in s, |(L x).det| • localPhaseFiberSumReal H s f (H x) ∂μ :=
      integral_image_eq_integral_abs_det_fderiv_smul μ source derivative injective _
    _ = ∫ x in s, f x ∂μ := integral_congr_ae ((ae_restrict_iff' source).mpr
      (Filter.Eventually.of_forall equality))

/-- A locally injective branch has at most one preimage, so its signed
sum has exactly the sum of input norms as its norm. -/
theorem norm_localPhaseFiberSumReal_of_injOn
    {X Y : Type*} {H : X → Y} {s : Set X} (injective : InjOn H s)
    (f : X → ℝ) (y : Y) :
    ‖localPhaseFiberSumReal H s f y‖ = localPhaseFiberSumReal H s (fun x => ‖f x‖) y := by
  by_cases member : y ∈ H '' s
  · obtain ⟨x, source, rfl⟩ := member
    rw [localPhaseFiberSumReal_apply_of_injOn injective f source,
      localPhaseFiberSumReal_apply_of_injOn injective (fun x => ‖f x‖) source]
  · rw [localPhaseFiberSumReal_eq_zero_of_notMem_image f member,
      localPhaseFiberSumReal_eq_zero_of_notMem_image (fun x => ‖f x‖) member, norm_zero]

end Boltzmann.HardSphere
