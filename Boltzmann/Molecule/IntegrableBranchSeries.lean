module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Absolutely summable integrable branch series

Locked source: arXiv:2408.07818v3, Appendix A (A.1)--(A.2),
printed page 187. This analytic utility supplies the missing distinction
between a countable family and an absolutely summable family. Integrable
terms with summable real integrals of their norms have pointwise absolutely
summable series almost everywhere, an integrable actual real sum, and the
exact integral interchange.

Both the almost-everywhere summability and integrability are proved from
Tonelli's nonnegative sum and its finite integral. The Bochner zero
convention is never used as a substitute for convergence. Dynamical
consumers must derive the hypotheses from the actual source partition
and the genuine branch change of variables.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

/-- Absolute L1 summability of a countable real branch family gives
actual almost-everywhere absolute convergence, integrability of the
literal series, and the exact integral interchange. -/
theorem ae_summable_norm_and_integrable_tsum_of_integral_norm
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (terms : ℕ → α → ℝ) (termIntegrable : ∀ index, Integrable (terms index) μ)
    (normIntegralSummable : Summable (fun index => ∫ point, ‖terms index point‖ ∂μ)) :
    (∀ᵐ point ∂μ, Summable (fun index => ‖terms index point‖)) ∧
      Integrable (fun point => ∑' index, terms index point) μ ∧
      (∫ point, ∑' index, terms index point ∂μ) =
        ∑' index, ∫ point, terms index point ∂μ := by
  have finiteTotal : (∑' index, ∫⁻ point, ‖terms index point‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (termIntegrable _)]
    exact normIntegralSummable.tsum_ofReal_ne_top
  have finitePointwise : ∀ᵐ point ∂μ, (∑' index, ‖terms index point‖ₑ) < ∞ := by
    apply ae_lt_top' (AEMeasurable.tsum
      (fun index => (termIntegrable index).aestronglyMeasurable.enorm))
    rw [lintegral_tsum
      (fun index => (termIntegrable index).aestronglyMeasurable.enorm)]
    exact finiteTotal
  have normSummable : ∀ᵐ point ∂μ, Summable (fun index => ‖terms index point‖) := by
    filter_upwards [finitePointwise] with point finite
    exact tsum_enorm_ne_top_iff_summable_norm.mp finite.ne
  have measurableSum : AEStronglyMeasurable
      (fun point => ∑' index, terms index point) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun bound point => ∑ index ∈ Finset.range bound, terms index point)
    · intro bound
      have reader : (fun point => ∑ index ∈ Finset.range bound, terms index point) =
          ∑ index ∈ Finset.range bound, terms index := by
        funext point
        simp only [Finset.sum_apply]
      rw [reader]
      exact Finset.aestronglyMeasurable_sum (Finset.range bound)
        (fun index _ => (termIntegrable index).aestronglyMeasurable)
    · filter_upwards [normSummable] with point summable
      exact summable.of_norm.hasSum.tendsto_sum_nat
  refine ⟨normSummable, ⟨measurableSum, ?_⟩, ?_⟩
  · change (∫⁻ point, ‖∑' index, terms index point‖ₑ ∂μ) < ∞
    apply lt_of_le_of_lt (lintegral_mono
      (fun _ => enorm_tsum_le_tsum_enorm)) ?_
    rw [lintegral_tsum
      (fun index => (termIntegrable index).aestronglyMeasurable.enorm)]
    exact finiteTotal.lt_top
  · exact (integral_tsum_of_summable_integral_norm
      termIntegrable normIntegralSummable).symm

end

end Boltzmann.Molecule
