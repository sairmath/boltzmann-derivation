module

public import Boltzmann.Estimates.Section14FiniteApproximationDiameter
public import Boltzmann.Estimates.Section14PaperOrderCutoff
public import Boltzmann.Estimates.Section14SameRepresentativeInput

/-! # P14.5: the same solution and exact current-layer cutoff in the finite sum -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

/-- The exact finite paper order cutoff and the SAME genuine q supply all
input, derivative and displacement conditions in the finite comparison.
The numerical diameter threshold is selected before q and the layer.
Consumer: the diameter contribution in (14.27), then P6.1/Theorem 1. -/
theorem section14_exists_sameRepresentative_finite_diameter_rate
    (d L : ℕ) (hd : 0 < d) (positiveLayers : 0 < L) (beta T : ℝ)
    (betaPositive : 0 < beta) (largeLayers : beta ≤ 40*(L : ℝ))
    (tau : PositiveLayerWidth) (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T)
    (R : ℝ≥0∞) (finite : R ≠ ⊤)
    (smallTime : 4096*section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ) ≤ 1/2) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ previous : ℕ, previous+1 ≤ L →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      let Lambda := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous+1)
      let count := section14PaperTreeOrderCount Lambda
      let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase) -
        section14FiniteZeroTreeApproximation count tau (tau.val : ℝ) input (freeTransport (-(tau.val : ℝ)) phase)) ≤
        ENNReal.ofReal (Real.sqrt epsilon) := by
  obtain ⟨epsilon₁,hε₁,budget⟩ := section14_exists_actualScale_diameter_budget d L hd
  refine ⟨min epsilon₁ (Real.exp (-2)), lt_min hε₁ (Real.exp_pos _), ?_⟩
  intro epsilon positive small previous inRange initial q solution differentiable jointBound Lambda count input
  have large : 1 < Lambda := section14_actualLambda_gt_one d L hd positive
    (small.trans (min_le_right _ _)) (previous+1) inRange
  have countBound : (count : ℝ) ≤ Lambda :=
    (section14PaperTreeOrderCount_lt large).le.trans (by linarith)
  have displacement := budget epsilon positive (small.trans (min_le_left _ _)) (previous+1) inRange count countBound
  obtain ⟨measurable,derivative,inputBound,gradientBound⟩ :=
    section14_sameRepresentative_input_bounds betaPositive.le tau timeBudget previous inRange
      solution differentiable jointBound
  exact section14_finite_actual_diameter_rate count hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange positive displacement input measurable derivative R finite inputBound gradientBound smallTime (tau.val : ℝ)

end
end Boltzmann.Molecule
