module

public import Boltzmann.Estimates.Section14ActualTreeSeries
public import Boltzmann.Estimates.Section14TreeBranchClassInput
public import Boltzmann.Molecule.Section14TreeOrderSplitSum

/-! # Proposition 14.4: actual order-zero input and positive tree coefficients -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

/-- The actual paper series coefficient: the initial input at order zero,
and the original signed tree-class coefficient at every positive order. -/
def section14TreeTermCoefficient {d : ℕ} (n : ℕ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  match n with
  | 0 => input rootPhase
  | k + 1 => section14TreeClassIntegralCoefficient (k + 1) tau time input rootPhase

/-- Summing the original fixed-order branch terms gives the actual
coefficient, including the unique empty input branch. This is the finite
factorization needed by P14.4's quadratic root recursion. -/
theorem section14TreeTermCoefficient_eq_branchSum {d : ℕ} (n : ℕ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    section14TreeTermCoefficient n tau time input rootPhase =
      letI := section14TreeTermClass_finite n
      letI : Fintype (Section14TreeTermClass n) := Fintype.ofFinite _
      ∑ term : Section14TreeTermClass n,
        section14TreeBranchSignedInput (section14TreeTermBranchEquiv n term).val tau time input rootPhase := by
  cases n with
  | zero =>
      letI : Fintype (Section14TreeTermClass 0) :=
        @Fintype.ofFinite _ (section14TreeTermClass_finite 0)
      haveI : Subsingleton (Section14TreeTermClass 0) := inferInstanceAs (Subsingleton Unit)
      rw [Fintype.sum_eq_single (show Section14TreeTermClass 0 from ())
        (fun x hx => (hx (Subsingleton.elim _ _)).elim)]
      rfl
  | succ n => rfl

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The actual full coefficient series, including the original input,
is absolutely summable. Consumer: its two-child Cauchy product in P14.4,
then P6.1/Theorem1. -/
theorem section14TreeTermCoefficient_summable
    (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    Summable (fun n : ℕ => ‖section14TreeTermCoefficient n tau time input rootPhase‖) ∧
      Summable (fun n : ℕ => section14TreeTermCoefficient n tau time input rootPhase) := by
  have positive := section14_actual_tree_series_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime rootPhase
  constructor
  · apply (summable_nat_add_iff 1).mp
    simpa only [section14TreeTermCoefficient, Real.norm_eq_abs] using positive.1
  · apply (summable_nat_add_iff 1).mp
    exact positive.2

end
end Boltzmann.Molecule
