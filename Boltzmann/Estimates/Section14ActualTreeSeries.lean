module

public import Boltzmann.Estimates.Section14TreeClassInputBound
public import Boltzmann.Molecule.Section14OriginalTreeClassSum
public import Boltzmann.Molecule.Section14OriginalTreeExponentialCount
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Proposition 14.4: absolute convergence of the actual original tree-class series -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

/-- The actual finite sum of signed original class integrals at one atom
order. The order-zero input in the paper is separate from this class sum. -/
def section14TreeClassIntegralCoefficient {d : ℕ} (n : ℕ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  section14TreeClassSum n (fun treeClass => section14TreeClassSignedInput treeClass tau time input rootPhase)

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

/-- The original C^n quotient count and the actual input integral estimate
give a geometric bound for the physical class coefficient. There is no
counting or coefficient-bound assumption. -/
theorem section14TreeClassIntegralCoefficient_abs_bound (n : ℕ) (rootPhase : PhasePoint d) :
    |section14TreeClassIntegralCoefficient n tau time input rootPhase| ≤
      H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) * (4096 * K * H) ^ n := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  have kNonnegative : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have hNonnegative : 0 ≤ H := ENNReal.toReal_nonneg
  have count : (Nat.card (Section14DescendantTreeClass n) : ℝ) ≤ (4096 : ℝ) ^ n := by
    exact_mod_cast section14OriginalTreeClass_card_le_exponential n
  calc
    _ ≤ ∑ treeClass : Section14DescendantTreeClass n, |section14TreeClassSignedInput treeClass tau time input rootPhase| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Section14DescendantTreeClass n, K ^ n * H ^ (n + 1) * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro treeClass _
      exact section14TreeClassSignedInput_abs_bound treeClass hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite rootPhase
    _ = (Nat.card (Section14DescendantTreeClass n) : ℝ) * (K ^ n * H ^ (n + 1) * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (4096 : ℝ) ^ n * (K ^ n * H ^ (n + 1) * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [pow_succ, mul_pow, mul_pow]; ring

/-- Under the explicit small-time geometric condition, the positive-order
series of the actual original class integrals is absolutely summable at
every root. This is required by the P14.4 series before its physical
recurrence and prescribed-solution identification; it is not those claims. -/
theorem section14_actual_tree_series_summable
    (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    Summable (fun n : ℕ => |section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase|) ∧
      Summable (fun n : ℕ => section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase) := by
  let ratio := 4096 * K * H
  have ratioNonnegative : 0 ≤ ratio := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    dsimp only [ratio]
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have geometric := (summable_geometric_of_lt_one ratioNonnegative smallTime).mul_left
    (H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) * ratio)
  have bound (n : ℕ) : |section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase| ≤
      H * Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) * ratio * ratio ^ n := by
    exact (section14TreeClassIntegralCoefficient_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite (n + 1) rootPhase).trans_eq (by
        dsimp only [ratio]
        rw [pow_succ]
        ring)
  have absolute : Summable (fun n : ℕ => |section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase|) :=
    geometric.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs, abs_abs] using bound n)
  exact ⟨absolute, Summable.of_norm (by simpa only [Real.norm_eq_abs] using absolute)⟩

end
end Boltzmann.Molecule
