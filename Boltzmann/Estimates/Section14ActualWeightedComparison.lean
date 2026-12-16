module

public import Boltzmann.Estimates.Section14ActualSeriesDifferenceSource
public import Boltzmann.Estimates.Section14PrescribedRootIntegrable
public import Boltzmann.Estimates.Section14ActualGainLossJointEquation
public import Boltzmann.Estimates.Section14RootTimeGaussian

/-! # Proposition 14.4: the actual Gaussian-weighted series/solution comparison step -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous
local notation "mu" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- An earlier-clock Gaussian bound on the difference of the actual tree
series and prescribed solution yields the explicit smaller bound at the
current clock. Both integral equations and both source integrabilities
are produced from the actual objects before subtraction. Consumer:
P14.4 identification by the finite uniform weighted difference, then
P6.1/Theorem1. The difference bound is an input to this comparison step,
not an assumed zero difference or prescribed-solution identification. -/
theorem section14ActualSeries_weighted_difference_bound
    (smallTime : 4096 * K * H < 1)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution (tau.val : ℝ) initial density)
    (initialRead : ∀ phase, input phase = (initial phase).toReal)
    (densityMeasurable : Measurable (fun p : ℝ × PhasePoint d => density p.1 p.2))
    {b b0 c C D : ℝ} (bPositive : 0 < b) (b0Positive : 0 < b0) (cPositive : 0 < c)
    (amplitudeNonnegative : 0 ≤ C) (differenceNonnegative : 0 ≤ D)
    (bLe : b ≤ sigma) (amplitude : H / (1 - 4096 * K * H) ≤ C)
    (densitySource : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      (density s phase).toReal ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2))
    (time : ℝ) (member : time ∈ paperSolutionTimeInterval (tau.val : ℝ))
    (base : b0 ≤ b - c * time)
    (earlierDifference : ∀ s ∈ Set.Ioo 0 time, ∀ phase : PhasePoint d,
      |section14ActualTreeSeries tau s input phase - (density s (freeTransport s phase)).toReal| ≤
        D * Real.exp (-(b - c * s) * ‖phase.2‖ ^ 2))
    (rootPhase : PhasePoint d) :
    Real.exp ((b - c * time) * ‖rootPhase.2‖ ^ 2) *
      |section14ActualTreeSeries tau time input rootPhase - (density time (freeTransport time rootPhase)).toReal| ≤
        (4 * C * D) * (Estimates.collisionLocalizationMass (b0 / 2) d).toReal *
          (2 * Real.sqrt time / Real.sqrt c + (1 + 2 / b0) * time) := by
  let A := section14ActualGainLossIntegrand tau time input rootPhase
  let B := section14PrescribedGainLossIntegrand density time rootPhase
  let weight := Real.exp ((b - c * time) * ‖rootPhase.2‖ ^ 2)
  let guard := fun parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    if parameters.1 ∈ Set.Ioo 0 time then
      Real.exp (-(c * (time - parameters.1)) * ‖rootPhase.2‖ ^ 2) *
        (collisionKernel rootPhase.2 parameters.2.2 parameters.2.1 * Real.exp (-b0 * ‖parameters.2.2‖ ^ 2))
    else 0
  have actualIntegrable : Integrable A mu := integrable_section14ActualGainLossIntegrand hd positiveLayers betaPositive
    largeLayers tau timeBudget previous inRange time member.2 input measurable spatial finite smallTime rootPhase
  have prescribedIntegrable : Integrable B mu := integrable_section14PrescribedGainLossIntegrand density densityMeasurable
    bPositive amplitudeNonnegative time (fun s hs phase => densitySource s ⟨hs.1.le, hs.2.le.trans member.2⟩ phase) rootPhase
  have equation : section14ActualTreeSeries tau time input rootPhase -
      (density time (freeTransport time rootPhase)).toReal = ∫ parameters, A parameters - B parameters ∂mu := by
    rw [section14ActualTreeSeries_eq_gainLossRootIntegral hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time member.2 input measurable spatial finite smallTime rootPhase,
      section14_prescribedSolution_eq_rootIntegral tau solution densityMeasurable bPositive amplitudeNonnegative
        densitySource time member rootPhase, integral_sub actualIntegrable prescribedIntegrable, initialRead rootPhase]
    ring
  have pointwise (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ‖weight * (A parameters - B parameters)‖ ≤ (4 * C * D) * guard parameters := by
    by_cases inside : parameters.1 ∈ Set.Ioo 0 time
    · have clockNonnegative : 0 ≤ c * parameters.1 := mul_nonneg cPositive.le inside.1.le
      have etaLe : b - c * parameters.1 ≤ sigma := (sub_le_self b clockNonnegative).trans bLe
      have densityEarlier (phase : PhasePoint d) :
          (density parameters.1 phase).toReal ≤ C * Real.exp (-(b - c * parameters.1) * ‖phase.2‖ ^ 2) := by
        apply (densitySource parameters.1 ⟨inside.1.le, inside.2.le.trans member.2⟩ phase).trans
        apply mul_le_mul_of_nonneg_left _ amplitudeNonnegative
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg ‖phase.2‖]
      have unweighted := section14ActualSeries_root_difference_bound hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time parameters.1 inside input measurable spatial finite smallTime density (b - c * parameters.1)
        C D amplitudeNonnegative differenceNonnegative etaLe amplitude densityEarlier (earlierDifference parameters.1 inside)
        rootPhase parameters.2.1 parameters.2.2
      have raw : |A parameters - B parameters| ≤ (4 * C * D) * collisionKernel rootPhase.2 parameters.2.2 parameters.2.1 *
          Real.exp (-(b - c * parameters.1) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(b - c * parameters.1) * ‖parameters.2.2‖ ^ 2) := by
        simpa only [A, B, section14PrescribedGainLossIntegrand, ite_eq_left inside] using unweighted
      have etaBase : b0 ≤ b - c * parameters.1 := by
        nlinarith [mul_nonneg cPositive.le (sub_nonneg.mpr inside.2.le)]
      have gaussian : weight * (Real.exp (-(b - c * parameters.1) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(b - c * parameters.1) * ‖parameters.2.2‖ ^ 2)) ≤
          Real.exp (-(c * (time - parameters.1)) * ‖rootPhase.2‖ ^ 2) * Real.exp (-b0 * ‖parameters.2.2‖ ^ 2) := by
        dsimp only [weight]
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr etaBase) (sq_nonneg ‖parameters.2.2‖)]
      calc
        _ = weight * |A parameters - B parameters| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        _ ≤ weight * ((4 * C * D) * collisionKernel rootPhase.2 parameters.2.2 parameters.2.1 *
            Real.exp (-(b - c * parameters.1) * ‖rootPhase.2‖ ^ 2) *
            Real.exp (-(b - c * parameters.1) * ‖parameters.2.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left raw (Real.exp_nonneg _)
        _ = ((4 * C * D) * collisionKernel rootPhase.2 parameters.2.2 parameters.2.1) *
            (weight * (Real.exp (-(b - c * parameters.1) * ‖rootPhase.2‖ ^ 2) *
            Real.exp (-(b - c * parameters.1) * ‖parameters.2.2‖ ^ 2))) := by ring
        _ ≤ ((4 * C * D) * collisionKernel rootPhase.2 parameters.2.2 parameters.2.1) *
            (Real.exp (-(c * (time - parameters.1)) * ‖rootPhase.2‖ ^ 2) * Real.exp (-b0 * ‖parameters.2.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left gaussian (mul_nonneg (by positivity) (collisionKernel_nonneg _ _ _))
        _ = _ := by dsimp only [guard]; rw [ite_eq_left inside]; ring
    · simp only [A, B, weight, guard, section14ActualGainLossIntegrand, section14PrescribedGainLossIntegrand,
        ite_eq_right inside, sub_self, mul_zero, norm_zero, le_refl]
  have majorant := section14_root_timeGaussian_integrable_and_bound b0Positive cPositive member.1 rootPhase.2
  rw [equation]
  calc
    _ = |∫ parameters, weight * (A parameters - B parameters) ∂mu| := by
      rw [integral_const_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ∫ parameters, ‖weight * (A parameters - B parameters)‖ ∂mu := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun parameters => weight * (A parameters - B parameters))
    _ ≤ ∫ parameters, (4 * C * D) * guard parameters ∂mu :=
      integral_mono ((actualIntegrable.sub prescribedIntegrable).const_mul weight).norm
        (majorant.1.const_mul (4 * C * D)) pointwise
    _ = (4 * C * D) * ∫ parameters, guard parameters ∂mu := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left majorant.2 (by positivity)).trans_eq (by ring)

end
end Boltzmann.Molecule
