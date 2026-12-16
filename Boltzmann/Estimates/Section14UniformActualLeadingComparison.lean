module

public import Boltzmann.Estimates.Section14PaperLeadingRegularCutoff
public import Boltzmann.Estimates.Section14UniformLeadingComparison

/-!
# Equation (14.27) for the entire original leading regular family

The exact original leading-class bijection and actual non-descendant
cancellation transport the existing uniform one-fifth comparison to the
whole canonical retained leading expression at the original current real
cutoff. The same solution q and preceding-layer input are retained.
The identification of this expression with prescribed physical IN remains
separate; this theorem supplies its complete regular leading estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

/-- Uniform numerical thresholds give the current-layer one-fifth budget
for the whole original leading regular sum and the SAME supplied solution q.
The exact real cutoff is produced at every current layer. -/
theorem section14_exists_uniform_actualLeading_comparison
    (d : ℕ) (hd : 0 < d) (T beta : ℝ) (betaPositive : 0 < beta)
    (R : ℝ≥0∞) (finite : R ≠ ⊤) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ tau : PositiveLayerWidth, (L : ℝ)*(tau.val : ℝ) ≤ T →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d => q p.1.val p.2) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d, Continuous (fun x : Position d => q s (x,v))) →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      ∀ previous : ℕ, previous+1 ≤ L →
      ∀ g : PhasePoint d → ℝ, Measurable g →
      bolNormReal (Boltzmann.layerBeta L beta previous) (fun z =>
        g z-(q ((previous : ℝ)*(tau.val : ℝ)) z).toReal) ≤
        ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d previous)) →
      let Lambda := (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous+1)
      1 < Lambda ∧ ∀ (parameters : MoleculeData.Definition320TParameters)
        (firstLayer : parameters.ell = 1) (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda),
      bolNormReal (Boltzmann.layerBeta L beta (previous+1)) (fun phase =>
        section14PaperLeadingRegularApproximation parameters firstLayer Lambda cap large epsilon tau g (freeTransport (-(tau.val : ℝ)) phase) -
        (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L d (previous+1))/5) := by
  obtain ⟨L₀, positiveL₀, leading⟩ :=
    section14_exists_uniform_leading_comparison d hd T beta betaPositive R finite
  refine ⟨L₀, positiveL₀, ?_⟩
  intro L inRangeL
  obtain ⟨epsilon₁, positive₁, comparison⟩ := leading L inRangeL
  refine ⟨min epsilon₁ (Real.exp (-2)), lt_min positive₁ (Real.exp_pos _), ?_⟩
  intro epsilon positive small tau timeBudget initial q solution joint spatial differentiable jointBound
    previous inRange g measurable previousError Lambda
  have small₁ : epsilon ≤ epsilon₁ := small.trans (min_le_left _ _)
  have small₂ : epsilon ≤ Real.exp (-2) := small.trans (min_le_right _ _)
  have large := section14_actualLambda_gt_one d L hd positive small₂ (previous+1) inRange
  refine ⟨large, ?_⟩
  intro parameters firstLayer cap largeLambda
  have bound := comparison epsilon positive small₁ tau timeBudget initial q solution joint spatial
    differentiable jointBound previous inRange g measurable previousError
  have actual (phase : PhasePoint d) := section14PaperLeadingRegularApproximation_eq_finite
    parameters firstLayer Lambda cap largeLambda hd positive tau g measurable
      (freeTransport (-(tau.val : ℝ)) phase)
  simp_rw [actual]
  exact bound

end
end Boltzmann.Molecule
