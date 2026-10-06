module

public import Boltzmann.Estimates.Section14ActualSeriesPrescribedIdentity

/-! # Explicit square-root layer budget for the actual Section 14 series -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- A common finite amplitude and explicit square-root time budgets supply
both convergence and comparison conditions of the actual tree-series
identity. Consumer: the SAME full-horizon representative on each paper layer,
then P14.4, P6.1 and Theorem 1. -/
theorem section14ActualTreeSeries_eq_prescribedSolution_of_smallTime
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution (tau.val : ℝ) initial density)
    (initialRead : ∀ phase, input phase = (initial phase).toReal)
    (densityMeasurable : Measurable (fun p : ℝ × PhasePoint d => density p.1 p.2))
    {b M : ℝ} (bPositive : 0 < b) (nonnegative : 0 ≤ M)
    (bLe : b ≤ section14IntermediateBeta L beta previous)
    (inputBound : (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal ≤ M)
    (densityBound : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      (density s phase).toReal ≤ M * Real.exp (-b * ‖phase.2‖ ^ 2))
    (unitTime : (tau.val : ℝ) ≤ 1) (weightTime : (tau.val : ℝ) ≤ b / 2)
    (treeTime : 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) *
      (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal ≤ 1 / 2)
    (comparisonTime : 8 * M * (Estimates.collisionLocalizationMass (b / 4) d).toReal *
      (3 + 4 / b) * Real.sqrt (tau.val : ℝ) < 1) :
    ∀ time ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      section14ActualTreeSeries tau time input phase = (density time (freeTransport time phase)).toReal := by
  let r := 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) *
    (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal
  have rSmall : r < 1 := lt_of_le_of_lt treeTime (by norm_num)
  have amplitude : (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal / (1-r) ≤ 2*M := by
    apply (div_le_iff₀ (sub_pos.mpr rSmall)).mpr
    have rLe : r ≤ 1/2 := treeTime
    nlinarith
  have timeRoot : (tau.val : ℝ) ≤ Real.sqrt (tau.val : ℝ) := by
    have square := Real.sq_sqrt (NNReal.coe_nonneg tau.val)
    have rootNonnegative := Real.sqrt_nonneg (tau.val : ℝ)
    nlinarith [sq_nonneg ((tau.val : ℝ) - Real.sqrt (tau.val : ℝ))]
  have factor : 2 * Real.sqrt (tau.val : ℝ) / Real.sqrt (1 : ℝ) +
      (1 + 2 / (b / 2)) * (tau.val : ℝ) ≤ (3 + 4 / b) * Real.sqrt (tau.val : ℝ) := by
    rw [Real.sqrt_one, div_one]
    have coefficient : 2 / (b / 2) = 4 / b := by ring
    rw [coefficient]
    nlinarith [mul_le_mul_of_nonneg_left timeRoot (by positivity : 0 ≤ 1 + 4 / b)]
  apply section14ActualTreeSeries_eq_prescribedSolution hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange input measurable spatial finite rSmall solution initialRead densityMeasurable
    bPositive (by positivity : 0 < b/2) (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 ≤ 2*M) bLe amplitude
  · intro s hs phase
    exact (densityBound s hs phase).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  · linarith
  · have mass : b / 2 / 2 = b / 4 := by ring
    rw [mass, show (4 : ℝ) * (2 * M) = 8 * M by ring]
    exact (mul_le_mul_of_nonneg_left factor (by positivity)).trans_lt
      (by simpa only [mul_assoc] using comparisonTime)

end
end Boltzmann.Molecule
