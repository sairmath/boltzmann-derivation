module

public import Boltzmann.Molecule.Definition93OriginalTwoClockResidualChart
public import Boltzmann.Molecule.Definition93OriginalTwoClockResidualMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Compact tests and signed transport in the original two-clock chart



Locked arXiv:2408.07818v3, Proposition 9.3(2), equations (9.33)--(9.34),
printed pages 79--80. The existing original residual chart is a genuine
homeomorphism, so its inverse preserves continuous compact tests. The
proved native map law transports the SAME signed residual-weighted test
with the exact inverse absolute time-gap power. Integrability on the
transformed native product implies integrability on original phase space.

Both real clocks and endpoint phases remain unchanged, including negative
clocks and natural dimension zero. The signed equality uses the ordinary
totalized Bochner integral; the separate L1 theorem supplies its genuine
integrability when the transformed product is integrable. No singular
zero-fiber evaluation, contact source law, or complete gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoClockSignedTransport

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private def residualHomeomorph (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 : PhasePoint d) : PhasePoint d ≃ₜ PhasePoint d where
  toEquiv := (OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7).toEquiv
  continuous_toFun := by
    change Continuous (OriginalTwoClockResidualChart.residual t1 t2 z1 z7)
    unfold OriginalTwoClockResidualChart.residual
    fun_prop
  continuous_invFun := by
    change Continuous (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7)
    unfold OriginalTwoClockResidualChart.inverseResidual
    fun_prop

/-- Pulling the original continuous compact test through the explicit
inverse retains both properties, without a supplied properness premise. -/
theorem inverse_test_continuous_hasCompactSupport
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (Q : PhasePoint d → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Continuous (fun r => Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r)) ∧
      HasCompactSupport
        (fun r => Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r)) := by
  let chart := residualHomeomorph t1 t2 different z1 z7
  have inverseContinuous :
      Continuous (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7) := by
    change Continuous chart.symm
    exact chart.symm.continuous
  refine ⟨hQ.comp inverseContinuous, ?_⟩
  change HasCompactSupport (Q ∘ chart.symm)
  exact hcompact.comp_homeomorph chart.symm

/-- Exact signed SAME-test transport. No measurability or finiteness
premise is needed for this equality of totalized Bochner integrals. -/
theorem integral_residual_weight_mul
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (F Q : PhasePoint d → ℝ) :
    (∫ phase : PhasePoint d,
      F (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase) * Q phase
        ∂volume) =
      (|t2 - t1| ^ d)⁻¹ *
        ∫ r : PhasePoint d,
          F r * Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r)
            ∂((volume : Measure (Position d)).prod
              (volume : Measure (Position d))) := by
  let chart := OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7
  have substitution := integral_map_equiv
    (μ := (volume : Measure (PhasePoint d))) chart (fun r => F r * Q (chart.symm r))
  have original : (∫ phase : PhasePoint d,
      F (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase) * Q phase
        ∂volume) =
      ∫ r, F r * Q (chart.symm r) ∂Measure.map chart volume := by
    rw [substitution]
    apply integral_congr_ae
    filter_upwards [] with phase
    rw [chart.symm_apply_apply]
    rfl
  have scalar : ((ENNReal.ofReal (|t2 - t1| ^ d))⁻¹).toReal =
      (|t2 - t1| ^ d)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) d)]
  rw [original]
  change (∫ r, F r * Q (chart.symm r)
    ∂Measure.map (OriginalTwoClockResidualChart.residualChart
      t1 t2 different z1 z7) volume) = _
  rw [OriginalTwoClockResidualMeasure.map_residualChart_volume,
    integral_smul_measure, scalar]
  rfl

/-- L1 of the transformed native product gives genuine original L1. The
finite inverse-gap measure multiplier is derived from distinct clocks. -/
theorem integrable_residual_weight_mul
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (F Q : PhasePoint d → ℝ)
    (transformed : Integrable
      (fun r => F r * Q (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r))
      ((volume : Measure (Position d)).prod (volume : Measure (Position d)))) :
    Integrable
      (fun phase => F (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase) * Q phase)
      (volume : Measure (PhasePoint d)) := by
  let chart := OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7
  have gap_ne : t2 - t1 ≠ 0 := sub_ne_zero.mpr different.symm
  have scalar_ne_top : (ENNReal.ofReal (|t2 - t1| ^ d))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr gap_ne) d)))
  have scaled := transformed.smul_measure scalar_ne_top
  have mapped : Integrable (fun r => F r * Q (chart.symm r))
      (Measure.map chart (volume : Measure (PhasePoint d))) := by
    change Integrable (fun r => F r * Q (chart.symm r))
      (Measure.map (OriginalTwoClockResidualChart.residualChart
        t1 t2 different z1 z7) volume)
    rw [OriginalTwoClockResidualMeasure.map_residualChart_volume]
    exact scaled
  have composed := (integrable_map_equiv chart (fun r => F r * Q (chart.symm r))).mp mapped
  have functions :
      (fun phase => F (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase) * Q phase) =
        ((fun r => F r * Q (chart.symm r)) ∘ chart) := by
    funext phase
    dsimp only [Function.comp_def]
    rw [chart.symm_apply_apply]
    rfl
  rw [functions]
  exact composed

end

end Boltzmann.Molecule.OriginalTwoClockSignedTransport
