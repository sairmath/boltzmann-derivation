module

public import Boltzmann.Estimates.Section14TreeRootConvolution
public import Boltzmann.Estimates.Section14RootSeriesInterchange
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Proposition 14.4: the actual original-class series satisfies its quadratic root equation -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

private instance kindFintype : Fintype AtomKind :=
  ⟨{.C, .O}, by intro kind; cases kind <;> simp⟩

/-- The actual paper tree series, including its original order-zero input.
Every positive coefficient remains the original signed class integral. -/
def section14ActualTreeSeries {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  ∑' n : ℕ, section14TreeTermCoefficient n tau time input rootPhase

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "mu" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

private theorem antidiagonal_sum (n : ℕ) (f g : ℕ → ℝ) :
    (∑ orders : Finset.HasAntidiagonal.antidiagonal n, f orders.val.1 * g orders.val.2) =
      ∑ orders ∈ Finset.HasAntidiagonal.antidiagonal n, f orders.1 * g orders.2 := by
  exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)
    (fun orders : ℕ × ℕ => f orders.1 * g orders.2)

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

private theorem convolution_summable (smallTime : 4096 * K * H < 1) (first second : PhasePoint d) :
    Summable (fun n : ℕ => ∑ orders : Finset.HasAntidiagonal.antidiagonal n,
      section14TreeTermCoefficient orders.val.1 tau time input first *
      section14TreeTermCoefficient orders.val.2 tau time input second) := by
  have firstSum := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime first).1
  have secondSum := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime second).1
  simp_rw [antidiagonal_sum _ (fun a => section14TreeTermCoefficient a tau time input first)
    (fun b => section14TreeTermCoefficient b tau time input second)]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm firstSum secondSum).of_norm

private theorem convolution_tsum (smallTime : 4096 * K * H < 1) (first second : PhasePoint d) :
    (∑' n : ℕ, ∑ orders : Finset.HasAntidiagonal.antidiagonal n,
      section14TreeTermCoefficient orders.val.1 tau time input first *
      section14TreeTermCoefficient orders.val.2 tau time input second) =
      section14ActualTreeSeries tau time input first * section14ActualTreeSeries tau time input second := by
  have firstSum := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime first).1
  have secondSum := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime second).1
  simp_rw [antidiagonal_sum _ (fun a => section14TreeTermCoefficient a tau time input first)
    (fun b => section14TreeTermCoefficient b tau time input second)]
  simpa only [section14ActualTreeSeries] using
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm firstSum secondSum).symm

/-- The actual infinite class-root integrand is exactly the quadratic
C/O expression of the same actual tree series. The two-child Cauchy
product is justified by the proved absolute coefficient convergence. -/
theorem section14_actual_root_series_eq_quadratic (smallTime : 4096 * K * H < 1)
    (rootPhase : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (∑' n : ℕ, section14TreeClassSum (n + 1) (fun treeClass =>
      section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters)) =
    ∑ kind : AtomKind,
      (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        (if parameters.1 ∈ Set.Ioo 0 time then
          section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).1 *
          section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).2
        else 0) := by
  simp_rw [section14TreeClassRootSum_eq_convolution]
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · simp only [ite_eq_left member]
    have each (kind : AtomKind) := (convolution_summable hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange parameters.1 input measurable spatial finite smallTime
      (section14BoltzmannBranchPair kind rootPhase parameters).1
      (section14BoltzmannBranchPair kind rootPhase parameters).2).mul_left
        ((if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0)
    rw [Summable.tsum_finsetSum (fun kind _ => each kind)]
    apply Finset.sum_congr rfl
    intro kind _
    rw [tsum_mul_left]
    rw [convolution_tsum hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange parameters.1
      input measurable spatial finite smallTime]
  · simp only [ite_eq_right member, mul_zero, Finset.sum_const_zero, tsum_zero]

/-- The original input plus its actual positive original-tree series
satisfies the physical signed C/O root equation. Finite/infinite integral
interchanges and the nonlinear product are all derived. Consumer:
P14.4's prescribed-solution identification, then P6.1/Theorem1. -/
theorem section14ActualTreeSeries_quadratic_root_equation
    (upper : time ≤ (tau.val : ℝ)) (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    section14ActualTreeSeries tau time input rootPhase = input rootPhase +
      ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
        ∑ kind : AtomKind,
          (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
            (if parameters.1 ∈ Set.Ioo 0 time then
              section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).1 *
              section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).2
            else 0) ∂mu := by
  have summable := (section14TreeTermCoefficient_summable hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite smallTime rootPhase).2
  rw [section14ActualTreeSeries, summable.tsum_eq_zero_add]
  change input rootPhase + (∑' n : ℕ, section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase) = _
  rw [section14_actual_tree_series_eq_rootIntegral hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite rootPhase upper smallTime]
  apply congrArg (fun value : ℝ => input rootPhase + value)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (section14_actual_root_series_eq_quadratic hd positiveLayers betaPositive largeLayers
    tau timeBudget previous inRange time input measurable spatial finite smallTime rootPhase)

end
end Boltzmann.Molecule
