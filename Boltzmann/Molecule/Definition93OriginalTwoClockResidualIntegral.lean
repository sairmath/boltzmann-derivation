module

public import Boltzmann.Molecule.Definition93OriginalTwoClockResidualMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Same-test integration in the original two-clock residual coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), (9.33)--(9.34),
printed pages 79--80. The original common phase and BOTH residuals are
retained in one arbitrary nonnegative joint test. The exact native change
of variables keeps the inverse time-gap Jacobian and reconstructs the
SAME common phase; no test is replaced by an independently chosen bound.

This is an ordinary volume identity, including natural dimension zero
and signed clocks. It does not evaluate a singular conditional measure at
residual zero or establish the opposed C/C source disintegration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoClockResidualIntegral

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact ordinary-volume two-residual substitution for the SAME joint
test, with its time-gap Jacobian. No measurability or finiteness assumption
on the nonnegative test is needed for a measurable equivalence. -/
theorem lintegral_same_joint_test {d : ℕ}
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d)
    (H : PhasePoint d → PhasePoint d → ℝ≥0∞) :
    (∫⁻ phase : PhasePoint d,
      H phase (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase)
        ∂volume) =
      (ENNReal.ofReal (|t2 - t1| ^ d))⁻¹ *
        ∫⁻ r : PhasePoint d,
          H (OriginalTwoClockResidualChart.inverseResidual t1 t2 z1 z7 r) r
            ∂((volume : Measure (Position d)).prod
              (volume : Measure (Position d))) := by
  let chart := OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7
  have substitution := lintegral_map_equiv
    (μ := (volume : Measure (PhasePoint d))) (fun r => H (chart.symm r) r) chart
  have original : (∫⁻ phase : PhasePoint d,
      H phase (OriginalTwoClockResidualChart.residual t1 t2 z1 z7 phase)
        ∂volume) =
      ∫⁻ r, H (chart.symm r) r ∂Measure.map chart volume := by
    rw [substitution]
    apply lintegral_congr
    intro phase
    rw [chart.symm_apply_apply]
    rfl
  rw [original]
  change (∫⁻ r, H (chart.symm r) r
    ∂Measure.map (OriginalTwoClockResidualChart.residualChart
      t1 t2 different z1 z7) volume) = _
  rw [OriginalTwoClockResidualMeasure.map_residualChart_volume,
    lintegral_smul_measure]
  rfl

end

end Boltzmann.Molecule.OriginalTwoClockResidualIntegral
