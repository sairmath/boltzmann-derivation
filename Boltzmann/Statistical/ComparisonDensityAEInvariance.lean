module

public import Boltzmann.Statistical.FiniteCorrelationError

/-!
# Almost-everywhere invariance in the one-particle comparison density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7,
Definition 1.3 and the exact product comparison in equation (1.18).

Phase-space AE equality of two specified comparison densities pulls back
through each actual coordinate of the finite configuration measure. The
coordinate projections are used only as quasi-measure-preserving maps:
they are not asserted measure-preserving under infinite ambient volume.
The SAME finite product and nonoverlap indicator then agree AE, including
the zero-particle product. Actual extended error integrals and BOTH guards
of FiniteCorrelationErrorBound are transported exactly.

No density finiteness, measurability, normalization, equation or error bound
is assumed. The evolution, diameter, particle number, time, indicator and
numerical bound remain unchanged. This is a representation identity, not a
quantitative convergence estimate or an ordinary-supremum norm transfer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Phase-AE equality gives AE equality of the literal finite-particle
comparison, with the same nonoverlap indicator and no finite-value premise. -/
theorem boltzmannProductComparison_congr_ae {d : ℕ}
    (ε : ℝ) (s : ℕ) {f g : Boltzmann.PhasePoint d → ℝ≥0∞}
    (heq : f =ᵐ[volume] g) :
    boltzmannProductComparison ε s f =ᵐ[volume]
      boltzmannProductComparison ε s g := by
  classical
  have hcoordinate (i : Fin s) :
      (fun z : Boltzmann.Configuration d s ↦ f (z i)) =ᵐ[volume]
        (fun z : Boltzmann.Configuration d s ↦ g (z i)) := by
    rw [Boltzmann.configuration_volume_eq_pi]
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin s ↦ (volume : Measure (Boltzmann.PhasePoint d))) i).ae_eq_comp heq
  have hall : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      ∀ i : Fin s, f (z i) = g (z i) := ae_all_iff.mpr hcoordinate
  filter_upwards [hall] with z hz
  unfold boltzmannProductComparison productDensity
  rw [Finset.prod_congr rfl (fun i _ ↦ hz i)]

/-- The exact extended equation-(1.18) error is unchanged by phase-AE
replacement of its one-particle comparison density. -/
theorem correlationErrorL1_congr_comparisonDensity_ae {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    {f g : Boltzmann.PhasePoint d → ℝ≥0∞} (heq : f =ᵐ[volume] g) :
    correlationErrorL1 ε W s t f = correlationErrorL1 ε W s t g := by
  apply lintegral_congr_ae
  filter_upwards [boltzmannProductComparison_congr_ae ε s heq] with z hz
  rw [hz]

/-- The real-representative error integral also respects the same AE
replacement. This identity does not assert its finite-error interpretation. -/
theorem realCorrelationErrorL1_congr_comparisonDensity_ae {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    {f g : Boltzmann.PhasePoint d → ℝ≥0∞} (heq : f =ᵐ[volume] g) :
    realCorrelationErrorL1 ε W s t f = realCorrelationErrorL1 ε W s t g := by
  apply lintegral_congr_ae
  filter_upwards [boltzmannProductComparison_congr_ae ε s heq] with z hz
  rw [hz]

/-- The guarded error bound is exactly invariant, retaining the same
correlation guard, transporting the comparison guard, and changing no bound. -/
theorem finiteCorrelationErrorBound_congr_comparisonDensity_ae {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0) (bound : ℝ)
    {f g : Boltzmann.PhasePoint d → ℝ≥0∞} (heq : f =ᵐ[volume] g) :
    FiniteCorrelationErrorBound ε W s t f bound ↔
      FiniteCorrelationErrorBound ε W s t g bound := by
  have hcomparison := boltzmannProductComparison_congr_ae ε s heq
  have herror := correlationErrorL1_congr_comparisonDensity_ae ε W s t heq
  constructor
  · rintro ⟨hfinite, hguard, hbound⟩
    refine ⟨hfinite, ?_, ?_⟩
    · filter_upwards [hguard, hcomparison] with z hz hzg
      rwa [← hzg]
    · rw [← herror]
      exact hbound
  · rintro ⟨hfinite, hguard, hbound⟩
    refine ⟨hfinite, ?_, ?_⟩
    · filter_upwards [hguard, hcomparison] with z hz hzg
      rwa [hzg]
    · rw [herror]
      exact hbound

end

end Boltzmann.Statistical
