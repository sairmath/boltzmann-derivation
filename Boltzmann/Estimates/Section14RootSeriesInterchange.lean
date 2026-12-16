module

public import Boltzmann.Estimates.Section14RootGaussianIntegrable
public import Boltzmann.Estimates.Section14FiniteCoefficientRootIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Proposition 14.4: the actual infinite class series commutes with the root integral -/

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
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous
local notation "mu" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))
local notation "G" => section14RootGaussianIntegrand sigma time rootPhase
local notation "F" => fun n parameters => section14TreeClassSum (n + 1) (fun treeClass =>
  section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters)

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- The proved exponential count of original classes turns the actual
root bounds into a geometric pointwise majorant. The input powers and
orders are the paper's actual tree orders, with no coefficient premise. -/
theorem section14TreeClassRootSum_abs_bound (n : ℕ)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    |F n parameters| ≤ (4096 * H ^ 2) * (4096 * K * H) ^ n * G parameters := by
  letI := section14DescendantTreeClass_finite (n + 1)
  letI : Fintype (Section14DescendantTreeClass (n + 1)) := Fintype.ofFinite _
  have kNonnegative : 0 ≤ K := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have gNonnegative := section14RootGaussianIntegrand_nonneg sigma time rootPhase parameters
  have count : (Nat.card (Section14DescendantTreeClass (n + 1)) : ℝ) ≤ (4096 : ℝ) ^ (n + 1) := by
    exact_mod_cast section14OriginalTreeClass_card_le_exponential (n + 1)
  calc
    _ ≤ ∑ treeClass : Section14DescendantTreeClass (n + 1),
        |section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Section14DescendantTreeClass (n + 1), (K ^ n * H ^ (n + 2)) * G parameters := by
      apply Finset.sum_le_sum
      intro treeClass _
      exact section14TreeClassRootIntegrand_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite treeClass rootPhase parameters
    _ = (Nat.card (Section14DescendantTreeClass (n + 1)) : ℝ) * ((K ^ n * H ^ (n + 2)) * G parameters) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (4096 : ℝ) ^ (n + 1) * ((K ^ n * H ^ (n + 2)) * G parameters) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [pow_succ, pow_add, mul_pow, mul_pow]; ring

/-- Absolute integrals of the actual finite class-root sums form a
summable series under the same explicit small-time condition as the
actual coefficient series. Its Gaussian integrability is produced from
the existing hard-sphere moment, not assumed by the caller. -/
theorem summable_integral_norm_section14TreeClassRootSum
    (upper : time ≤ (tau.val : ℝ)) (smallTime : 4096 * K * H < 1) :
    Summable (fun n : ℕ => ∫ parameters, ‖F n parameters‖ ∂mu) := by
  have sigmaPositive : 0 < sigma := lt_of_lt_of_le (by positivity : 0 < 9 * beta / 20)
    (section14IntermediateBeta_ge_last betaPositive.le inRange)
  have gaussian := integrable_section14RootGaussianIntegrand sigmaPositive time rootPhase
  have ratioNonnegative : 0 ≤ 4096 * K * H := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have geometric := (summable_geometric_of_lt_one ratioNonnegative smallTime).mul_left
    (4096 * H ^ 2 * ∫ parameters, G parameters ∂mu)
  apply geometric.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (integral_nonneg (fun parameters => norm_nonneg (F n parameters)))]
  have rootIntegrable := integrable_section14TreeClassRootSum hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite rootPhase (n + 1)
  calc
    _ ≤ ∫ parameters, (4096 * H ^ 2) * (4096 * K * H) ^ n * G parameters ∂mu := by
      apply integral_mono rootIntegrable.norm (gaussian.const_mul _)
      intro parameters
      simpa only [Real.norm_eq_abs] using section14TreeClassRootSum_abs_bound hd positiveLayers betaPositive largeLayers
        tau timeBudget previous inRange time input measurable spatial finite rootPhase n parameters
    _ = _ := by rw [integral_const_mul]; ring

/-- The positive-order series of the actual original tree coefficients
is the physical root integral of the infinite actual class-root sum.
Both finite and infinite interchanges are justified by produced
integrability and absolute integral summability. Consumer: P14.4's
quadratic Duhamel identity, then P6.1/Theorem1. -/
theorem section14_actual_tree_series_eq_rootIntegral
    (upper : time ≤ (tau.val : ℝ)) (smallTime : 4096 * K * H < 1) :
    (∑' n : ℕ, section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase) =
      ∫ parameters, ∑' n : ℕ, F n parameters ∂mu := by
  calc
    _ = ∑' n : ℕ, ∫ parameters, F n parameters ∂mu := by
      apply tsum_congr
      intro n
      exact section14TreeClassIntegralCoefficient_eq_rootIntegral hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time upper input measurable spatial finite rootPhase (n + 1)
    _ = _ := integral_tsum_of_summable_integral_norm
      (fun n => integrable_section14TreeClassRootSum hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time upper input measurable spatial finite rootPhase (n + 1))
      (summable_integral_norm_section14TreeClassRootSum hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite rootPhase upper smallTime)

end
end Boltzmann.Molecule
