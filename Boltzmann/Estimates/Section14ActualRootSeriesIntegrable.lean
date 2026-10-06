module

public import Boltzmann.Estimates.Section14ActualQuadraticSeries

/-! # Proposition 14.4: genuine integrability of the infinite actual root series -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators Topology
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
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

include hd positiveLayers betaPositive largeLayers timeBudget inRange upper measurable spatial finite

/-- The infinite actual class-root sum is genuinely Bochner integrable.
Finite partial sums supply its AE measurability; the produced geometric
Gaussian bound supplies its finite integral. Consumer: Fubini for the
literal physical gain-loss expression in P14.4, then P6.1/Theorem1. -/
theorem integrable_section14ActualRootSeries (smallTime : 4096 * K * H < 1) :
    Integrable (fun parameters => ∑' n : ℕ, F n parameters) mu := by
  have ratioNonnegative : 0 ≤ 4096 * K * H := by
    have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
    unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
    positivity
  have geometric := summable_geometric_of_lt_one ratioNonnegative smallTime
  have bound (n : ℕ) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ‖F n parameters‖ ≤ (4096 * H ^ 2 * G parameters) * (4096 * K * H) ^ n := by
    have actual := section14TreeClassRootSum_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time input measurable spatial finite rootPhase n parameters
    simpa only [Real.norm_eq_abs, mul_right_comm (4096 * H ^ 2)] using actual
  have absolute (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      Summable (fun n : ℕ => ‖F n parameters‖) :=
    (geometric.mul_left (4096 * H ^ 2 * G parameters)).of_norm_bounded
      (fun n => by simpa only [norm_norm] using bound n parameters)
  have finiteRoot (n : ℕ) : Integrable (F n) mu :=
    integrable_section14TreeClassRootSum hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
      time upper input measurable spatial finite rootPhase (n + 1)
  have partialMeasurable (n : ℕ) : AEStronglyMeasurable (fun parameters => ∑ k ∈ Finset.range n, F k parameters) mu :=
    (integrable_finsetSum (Finset.range n) (fun k _ => finiteRoot k)).aestronglyMeasurable
  have measurableSum : AEStronglyMeasurable (fun parameters => ∑' n : ℕ, F n parameters) mu :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop partialMeasurable
      (Filter.Eventually.of_forall (fun parameters => (absolute parameters).of_norm.tendsto_sum_tsum_nat))
  have sigmaPositive : 0 < sigma := lt_of_lt_of_le (by positivity : 0 < 9 * beta / 20)
    (section14IntermediateBeta_ge_last betaPositive.le inRange)
  apply ((integrable_section14RootGaussianIntegrand sigmaPositive time rootPhase).const_mul
    (4096 * H ^ 2 / (1 - 4096 * K * H))).mono' measurableSum
  apply Filter.Eventually.of_forall
  intro parameters
  calc
    _ ≤ ∑' n : ℕ, ‖F n parameters‖ := norm_tsum_le_tsum_norm (absolute parameters)
    _ ≤ ∑' n : ℕ, (4096 * H ^ 2 * G parameters) * (4096 * K * H) ^ n :=
      Summable.tsum_le_tsum (fun n => bound n parameters) (absolute parameters)
        (geometric.mul_left (4096 * H ^ 2 * G parameters))
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ratioNonnegative smallTime]; ring

end
end Boltzmann.Molecule
