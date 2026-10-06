module

public import Boltzmann.Estimates.Section14ActualGainLossEquation

/-! # Proposition 14.4: the actual series equation in the joint comparison measure -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The actual tree series has the joint gain-loss root-integral form
used by the prescribed-solution comparison. This is the already proved
physical equation with the already proved integrability, not a new
operator or recurrence premise. Consumer: actual P14.4 identification,
then P6.1/Theorem1. -/
theorem section14ActualTreeSeries_eq_gainLossRootIntegral
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)
    (smallTime : 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) *
      (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal < 1) (rootPhase : PhasePoint d) :
    section14ActualTreeSeries tau time input rootPhase = input rootPhase +
      ∫ parameters, section14ActualGainLossIntegrand tau time input rootPhase parameters
        ∂((volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) := by
  rw [section14ActualTreeSeries_gain_loss_equation hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite smallTime rootPhase]
  apply congrArg (fun value : ℝ => input rootPhase + value)
  symm
  have integrable := integrable_section14ActualGainLossIntegrand hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite smallTime rootPhase
  rw [integral_prod _ integrable, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [integrable.prod_right_ae] with s slice
  rw [integral_prod_symm _ slice]
  by_cases inside : s ∈ Set.Ioo 0 time
  · simp only [Set.indicator_of_mem inside, section14ActualGainLossIntegrand, ite_eq_left inside]
  · simp only [Set.indicator_of_notMem inside, section14ActualGainLossIntegrand, ite_eq_right inside, integral_zero]

end
end Boltzmann.Molecule
