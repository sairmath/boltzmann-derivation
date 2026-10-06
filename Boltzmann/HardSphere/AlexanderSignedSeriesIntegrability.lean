module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrability of a genuinely summable signed branch series

The local Jacobian argument will supply each integral of the branch norm.
The physical finite-fiber argument will supply pointwise summability.
This analytic lemma proves integrability, not just an equality of Bochner
integrals that could otherwise use the nonintegrable-to-zero convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory ENNReal
open scoped Topology

/-- A countable real branch series is integrable when each branch is
integrable, its actual pointwise series converges almost everywhere, and
the integrals of the branch norms are summable. -/
theorem integrable_real_tsum_of_summable_integral_norm
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ)
    (branches : ∀ n, Integrable (F n) μ)
    (pointwise : ∀ᵐ x ∂μ, Summable (fun n => F n x))
    (normIntegrals : Summable (fun n => ∫ x, ‖F n x‖ ∂μ)) :
    Integrable (fun x => ∑' n, F n x) μ := by
  have measurable : AEStronglyMeasurable (fun x => ∑' n, F n x) μ := by
    apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n x => ∑ i ∈ Finset.range n, F i x)
    · intro n
      exact (integrable_finsetSum (Finset.range n) (fun i _ => branches i)).1
    · filter_upwards [pointwise] with x summable
      exact summable.hasSum.tendsto_sum_nat
  have finiteNorm : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) ≠ ∞ := by
    have each (n : ℕ) : ∫⁻ x, ‖F n x‖ₑ ∂μ = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
      calc
        (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
          (ofReal_integral_norm_eq_lintegral_enorm (branches n)).symm
        _ = ENNReal.ofReal ‖∫ x, ‖F n x‖ ∂μ‖ := by
          rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F n x)))]
        _ = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by simp only [ofReal_norm]
    rw [funext each]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 normIntegrals.abs
  refine ⟨measurable, ?_⟩
  change (∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ) < ∞
  calc
    (∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ) ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ :=
      lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ := lintegral_tsum (fun n => (branches n).1.enorm)
    _ < ∞ := lt_top_iff_ne_top.mpr finiteNorm

end Boltzmann.HardSphere
