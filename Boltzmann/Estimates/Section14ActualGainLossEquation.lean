module

public import Boltzmann.Estimates.Section14ActualRootSeriesIntegrable

/-! # Equation (14.20): the actual series in the original gain-loss integration order -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

private instance kindFintype : Fintype AtomKind :=
  ⟨{.C, .O}, by intro kind; cases kind <;> simp⟩

/-- The literal gain-minus-loss expression of the actual original tree
series, with its physical time cutoff and unchanged positive flux. -/
def section14ActualGainLossIntegrand {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) : ℝ :=
  if parameters.1 ∈ Set.Ioo 0 time then
    collisionKernel rootPhase.2 parameters.2.2 parameters.2.1 *
      (section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair .C rootPhase parameters).1 *
        section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair .C rootPhase parameters).2 -
      section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair .O rootPhase parameters).1 *
        section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair .O rootPhase parameters).2)
  else 0

private theorem kindSum_gainLoss {d : ℕ} (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (∑ kind : AtomKind,
      (if kind = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        (if parameters.1 ∈ Set.Ioo 0 time then
          section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).1 *
          section14ActualTreeSeries tau parameters.1 input (section14BoltzmannBranchPair kind rootPhase parameters).2
        else 0)) = section14ActualGainLossIntegrand tau time input rootPhase parameters := by
  rw [show (Finset.univ : Finset AtomKind) = {.C, .O} from rfl]
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · simp [section14ActualGainLossIntegrand, member, collisionKernel, HardSphere.collisionCoefficient]
    ring
  · simp [section14ActualGainLossIntegrand, member]

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "mu" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

include hd positiveLayers betaPositive largeLayers timeBudget inRange upper measurable spatial finite

/-- The literal physical gain-loss integrand of the actual series is
integrable, produced from the original class-root sum. This justifies
the paper's clock/velocity/full-sphere Fubini order. -/
theorem integrable_section14ActualGainLossIntegrand (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    Integrable (section14ActualGainLossIntegrand tau time input rootPhase) mu := by
  apply (integrable_section14ActualRootSeries hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite rootPhase smallTime).congr
  exact Filter.Eventually.of_forall (fun parameters =>
    (section14_actual_root_series_eq_quadratic hd positiveLayers betaPositive largeLayers tau timeBudget previous inRange
      time input measurable spatial finite smallTime rootPhase parameters).trans
        (kindSum_gainLoss tau time input rootPhase parameters))

/-- The actual original tree series satisfies precisely the physical
positive-flux gain-minus-loss equation, with outer time, then partner
velocity, then the original unnormalized full sphere. Integrability and
Fubini are proved before changing order. Consumer: P14.4's prescribed
solution identification, then P6.1/Theorem1. -/
theorem section14ActualTreeSeries_gain_loss_equation (smallTime : 4096 * K * H < 1) (rootPhase : PhasePoint d) :
    section14ActualTreeSeries tau time input rootPhase = input rootPhase +
      ∫ s in Set.Ioo 0 time, ∫ partner : Velocity d, ∫ normal : HardSphere.CollisionNormal d,
        collisionKernel rootPhase.2 partner normal *
          (section14ActualTreeSeries tau s input (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).1 *
            section14ActualTreeSeries tau s input (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).2 -
          section14ActualTreeSeries tau s input (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).1 *
            section14ActualTreeSeries tau s input (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).2)
          ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume := by
  have actual := section14ActualTreeSeries_quadratic_root_equation hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time input measurable spatial finite upper smallTime rootPhase
  simp_rw [kindSum_gainLoss] at actual
  rw [actual]
  apply congrArg (fun value : ℝ => input rootPhase + value)
  have integrable := integrable_section14ActualGainLossIntegrand hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite smallTime rootPhase
  rw [integral_prod _ integrable, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [integrable.prod_right_ae] with s slice
  rw [integral_prod_symm _ slice]
  by_cases member : s ∈ Set.Ioo 0 time
  · simp only [Set.indicator_of_mem member, section14ActualGainLossIntegrand, ite_eq_left member]
  · simp only [Set.indicator_of_notMem member, section14ActualGainLossIntegrand, ite_eq_right member, integral_zero]

end
end Boltzmann.Molecule
