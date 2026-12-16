module

public import Boltzmann.Main.FullHorizonGenuineRepresentative
public import Boltzmann.Estimates.Section14UniformLeadingComparison

/-! # Original data and the preceding-layer error give the same-solution leading budget (14.27) -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule MeasureTheory
open scoped ENNReal
noncomputable section

/-- Select numerical thresholds first, then ONE genuine original-source q.
The actual previous-layer input g needs only measurability and the paper's
inductive remainder bound. The exact current-cutoff finite leading tree
sum is within epsilon^theta_current/5 of this SAME q at the current beta
weight. Consumer: physical leading identification, P6.1 and Theorem 1. -/
theorem theoremOneClassical_exists_sameRepresentative_leadingComparison
    (d : ℕ) (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (T beta A B₀ : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta) :
    let N := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d
    let J := N + (d : ℝ≥0∞)*theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∃ epsilon₀ : {L : ℕ // L₀ ≤ L} → ℝ,
      (∀ L, 0 < epsilon₀ L) ∧
      ∀ (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
        FiniteIntervalClassicalBoltzmannSolution T f₀ f →
        maxwellianEssSupBound beta A f T →
        Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀ →
        ∃ q : TimeDependentDensity d,
          FiniteIntervalClassicalBoltzmannSolution T f₀ q ∧
          Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d => q p.1.val p.2) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            (∀ v : Boltzmann.Velocity d, Continuous (fun x : Boltzmann.Position d => q s (x,v))) ∧
            (∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x,v) = f s (x,v)) ∧
            bolNorm beta (q s) ≤ N ∧ totalMass (q s) = 1) ∧
          (∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
            DifferentiableAt ℝ (fun x : Boltzmann.Position d => (q s (x,z.2)).toReal) z.1) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            bolNorm beta (q s) + bolNorm beta (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal
              ‖gradient (fun x : Boltzmann.Position d => (q s (x,z.2)).toReal) z.1‖) ≤ J) ∧
          ∀ L : {L : ℕ // L₀ ≤ L}, ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ L →
          ∀ tau : PositiveLayerWidth, (L.val : ℝ)*(tau.val : ℝ) ≤ T →
          ∀ previous : ℕ, previous+1 ≤ L.val →
          ∀ g : Boltzmann.PhasePoint d → ℝ, Measurable g →
          bolNormReal (Boltzmann.layerBeta L.val beta previous) (fun z =>
            g z-(q ((previous : ℝ)*(tau.val : ℝ)) z).toReal) ≤
            ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L.val d previous)) →
          let Lambda := (Section10.RealScaleSequence.ofParameters d L.val epsilon).Lambda (previous+1)
          let count := section14PaperTreeOrderCount Lambda
          bolNormReal (Boltzmann.layerBeta L.val beta (previous+1)) (fun phase =>
            section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) g
              (freeTransport (-(tau.val : ℝ)) phase) -
            (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal) ≤
            ENNReal.ofReal (epsilon^(Boltzmann.layerTheta L.val d (previous+1))/5) := by
  intro N J
  have hJ : J ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d,
      ENNReal.mul_ne_top (by simp) (theoremOneSpatialIncrementBolCoefficient_ne_top beta T A B₀ d)⟩
  obtain ⟨L₀,hL₀,budget⟩ := section14_exists_uniform_leading_comparison
    d (by omega) T beta hbeta J hJ
  choose epsilon₀ positive approximation using (fun L : {L : ℕ // L₀ ≤ L} => budget L.val L.property)
  refine ⟨L₀,hL₀,epsilon₀,positive,?_⟩
  intro f₀ f solution bound regularity
  obtain ⟨_hC,q,_finiteQ,joint,props,_qtime,_initial,_duhamel,_AEgradient,
      classical,_gradientMeas,_gradientSpec,_finiteJ,differentiable,jointBound,_field⟩ :=
    theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  refine ⟨q,classical,joint,?_,differentiable,fun s hs => (jointBound s hs).1,?_⟩
  · intro s hs
    exact ⟨(props s hs).2.1,(props s hs).2.2.1,(props s hs).2.2.2.2.2.1,(props s hs).2.2.2.2.2.2.2⟩
  · intro L epsilon he small tau timeBudget previous inRange g mg error
    exact approximation L epsilon he small tau timeBudget (f₀ : NonnegativePhaseDensity d) q classical joint
      (fun s hs => (props s hs).2.1) differentiable (fun s hs => (jointBound s hs).1) previous inRange g mg error

end
end Boltzmann.Main
