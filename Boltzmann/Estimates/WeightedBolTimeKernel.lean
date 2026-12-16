module

public import Boltzmann.Estimates.WeightedBolPreliminary
public import Boltzmann.Estimates.SingularVolterra

/-!
# Genuine singular-time integrability of the auxiliary Bol sums

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The candidate's actual pointwise Gaussian cap supplies a finite
uniform-in-time bound for each fixed positive lattice scale. Measurability
of its real weighted sum on the literal closed-time carrier then yields
genuine half-singular product integrability.

This uses no finite ordinary norm, no desired Volterra inequality, and
no scale-uniform preliminary bound. The sum is proved finite before its
real value is bounded. Outside-interval density values are unconstrained.
The pointwise cap and exact time measurability are precisely the properties
constructed for the continuous candidate; they are not consequences of
a phase-essential cap for arbitrary representatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A genuine pointwise Gaussian cap and actual restricted-time
measurability prove singular-time integrability of each positive-scale
weighted ordinary-cell sum. The nonlinear inequality is not assumed. -/
theorem intervalIntegrable_halfSingularKernel_weightedBol_of_pointwise_gaussian
    {d : ℕ} {T A lambda : ℝ} {eta : ℝ → ℝ} {f : TimeDependentDensity d}
    (hlambda : 0 < lambda)
    (hsource : ∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (hmeas : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (eta s.1) (f s.1) k).toReal))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (eta s) (f s) k).toReal) volume 0 t := by
  let C : ℝ≥0∞ :=
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
      ENNReal.ofReal A
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (summable_latticeExponentialWeight hlambda d).tsum_ofReal_ne_top ENNReal.ofReal_ne_top
  have hrestricted : AEStronglyMeasurable (fun s : ℝ ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (eta s) (f s) k).toReal) (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hmeas).aestronglyMeasurable
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded hrestricted (M := C.toReal) _ ht
  intro s hs
  have hbound := tsum_latticeExponentialWeight_mul_bolLocalSup_le_of_pointwise_gaussian
    (le_refl (eta s)) lambda (hsource s hs)
  have hfinite : (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      bolLocalSup (eta s) (f s) k) ≠ ⊤ := ne_top_of_le_ne_top hC hbound
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hreal := ENNReal.toReal_mono hC hbound
  exact hreal

end

end Boltzmann.Estimates
