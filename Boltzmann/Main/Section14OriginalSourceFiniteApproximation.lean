module

public import Boltzmann.Main.FullHorizonGenuineRepresentative
public import Boltzmann.Estimates.Section14UniformSameRepresentativeApproximation

/-! # The original data produce one genuine q and its uniform finite leading approximation -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule MeasureTheory
open scoped ENNReal
noncomputable section

/-- L0 and the diameter threshold for every permitted L are selected from
the original numerical data BEFORE initial data and the solution. ONE
original-source genuine representative q is then selected, retains its
original-beta density/gradient bounds and spatial-AE equality to f, and
satisfies the actual finite leading-tree approximation uniformly for all
target times and layers. Consumer: (14.27), P6.1 and Theorem 1. -/
theorem theoremOneClassical_exists_sameRepresentative_finiteTreeApproximation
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
          let Lambda := (Section10.RealScaleSequence.ofParameters d L.val epsilon).Lambda (previous+1)
          let count := section14PaperTreeOrderCount Lambda
          let input := fun z : Boltzmann.PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
          bolNormReal (section14IntermediateBeta L.val beta previous) (fun phase =>
            section14FinitePositiveTreeApproximation count epsilon tau (tau.val : ℝ) input
              (freeTransport (-(tau.val : ℝ)) phase) -
            (q (((previous+1 : ℕ) : ℝ)*(tau.val : ℝ)) phase).toReal) ≤
            ENNReal.ofReal (Real.sqrt epsilon+epsilon) := by
  intro N J
  have hJ : J ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d,
      ENNReal.mul_ne_top (by simp) (theoremOneSpatialIncrementBolCoefficient_ne_top beta T A B₀ d)⟩
  obtain ⟨L₀,hL₀,budget⟩ := section14_exists_uniform_sameRepresentative_finite_approximation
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
  · intro L epsilon he small tau timeBudget previous inRange
    exact approximation L epsilon he small tau timeBudget (f₀ : NonnegativePhaseDensity d) q classical joint
      (fun s hs => (props s hs).2.1) differentiable (fun s hs => (jointBound s hs).1) previous inRange

end
end Boltzmann.Main
