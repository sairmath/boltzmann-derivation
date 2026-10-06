module

public import Boltzmann.Estimates.Section14ActualQuadraticSeries

/-! # Proposition 14.4: a produced Gaussian envelope for the actual full tree series -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The actual full coefficient sequence obeys the same geometric
Gaussian bound, including the order-zero input. -/
theorem section14TreeTermCoefficient_abs_bound (n : ℕ) (rootPhase : PhasePoint d) :
    |section14TreeTermCoefficient n tau time input rootPhase| ≤
      H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) * (4096 * K * H) ^ n := by
  cases n with
  | zero =>
      have inputBound := section14TreeBranchSignedInput_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite none rootPhase
      simpa only [section14TreeTermCoefficient, section14TreeBranchSignedInput, section14TreeBranchOrder,
        pow_zero, zero_add, pow_one, one_mul, mul_one] using inputBound
  | succ n =>
      exact section14TreeClassIntegralCoefficient_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite (n + 1) rootPhase

/-- The actual original tree series has a uniform Gaussian envelope
produced from the input norm and the geometric tree count. Consumer:
its physical collision integrability and prescribed-solution comparison
in P14.4, then positive-layer P6.1/Theorem1. -/
theorem section14ActualTreeSeries_abs_bound (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    |section14ActualTreeSeries tau time input rootPhase| ≤
      (H / (1 - 4096 * K * H)) * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) := by
  have absolute := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime rootPhase).1
  have ratioNonnegative : 0 ≤ 4096 * K * H := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have geometric := (summable_geometric_of_lt_one ratioNonnegative smallTime).mul_left
    (H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2))
  calc
    _ ≤ ∑' n : ℕ, ‖section14TreeTermCoefficient n tau time input rootPhase‖ := by
      simpa only [section14ActualTreeSeries, Real.norm_eq_abs] using norm_tsum_le_tsum_norm absolute
    _ ≤ ∑' n : ℕ, H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) * (4096 * K * H) ^ n := by
      apply Summable.tsum_le_tsum _ absolute geometric
      intro n
      simpa only [Real.norm_eq_abs] using section14TreeTermCoefficient_abs_bound hd positiveLayers betaPositive largeLayers
        tau timeBudget previous inRange time input measurable spatial finite n rootPhase
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ratioNonnegative smallTime]; ring

end
end Boltzmann.Molecule
