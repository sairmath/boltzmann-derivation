module

public import Boltzmann.Estimates.Section14FiniteApproximationDiameter
public import Boltzmann.Estimates.Section14ActualTreeBolSeries
public import Boltzmann.Estimates.Section14ActualQuadraticSeries

/-! # P14.4: split the actual convergent series into its finite approximation and tail -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40*(L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T) (previous : ℕ) (inRange : previous+1 ≤ L)
  (time : ℝ) (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ v : Velocity d, Continuous (fun x : Position d => input (x,v)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "ratio" => 4096*(section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ))*H
include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The actual absolutely convergent original class series splits at the
specified order into its literal finite approximation and original tail.
Summability is produced by the existing actual tree bound. Consumer:
F(app)+F(rem) in (14.17), then P14.5/P6.1 and Theorem 1. -/
theorem section14_actual_series_eq_finite_add_tail (smallTime : ratio < 1)
    (offset : ℕ) (root : PhasePoint d) :
    section14ActualTreeSeries tau time input root =
      section14FiniteZeroTreeApproximation offset tau time input root +
        ∑' n : ℕ, section14TreeClassIntegralCoefficient (n+offset+1) tau time input root := by
  have fullSummable := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime root).2
  have positiveSummable := (section14_actual_tree_series_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime root).2
  have full : section14ActualTreeSeries tau time input root =
      input root + ∑' n : ℕ, section14TreeClassIntegralCoefficient (n+1) tau time input root := by
    simpa only [section14ActualTreeSeries, Finset.sum_range_one, section14TreeTermCoefficient] using
      (fullSummable.sum_add_tsum_nat_add 1).symm
  have split := positiveSummable.sum_add_tsum_nat_add offset
  rw [full, ← split]
  unfold section14FiniteZeroTreeApproximation
  rw [Fin.sum_univ_eq_sum_range (fun n => section14TreeClassIntegralCoefficient (n+1) tau time input root) offset]
  ring

/-- The difference of the actual finite zero approximation from the full
series is its signed tail, and inherits the existing geometric Bol bound.
No approximation/solution identity or tail estimate is a premise. -/
theorem section14_finite_zero_remainder_bol_bound (smallTime : ratio < 1) (offset : ℕ) :
    bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
      section14FiniteZeroTreeApproximation offset tau time input (freeTransport (-(tau.val : ℝ)) phase) -
        section14ActualTreeSeries tau time input (freeTransport (-(tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (H*ratio^(offset+1)/(1-ratio)) := by
  have expression : (fun phase : PhasePoint d =>
      section14FiniteZeroTreeApproximation offset tau time input (freeTransport (-(tau.val : ℝ)) phase) -
        section14ActualTreeSeries tau time input (freeTransport (-(tau.val : ℝ)) phase)) =
      (fun phase => -(∑' n : ℕ, section14TreeClassIntegralCoefficient (n+offset+1) tau time input
        (freeTransport (-(tau.val : ℝ)) phase))) := by
    funext phase
    rw [section14_actual_series_eq_finite_add_tail hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite smallTime offset]
    ring
  rw [expression]
  simpa only [bolNormReal, abs_neg] using
    section14_actual_tree_series_tail_bol_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite smallTime offset

end
end Boltzmann.Molecule
