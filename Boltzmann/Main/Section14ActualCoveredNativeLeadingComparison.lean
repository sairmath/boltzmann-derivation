module

public import Boltzmann.Main.FullHorizonGenuineRepresentative
public import Boltzmann.Estimates.Section14ActualNativeLeadingComparison
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# The actual covered preceding factor and the same-solution leading budget

Select the original numerical thresholds before the data and physical
parameters, then select one genuine classical representative from the
original Maxwellian and initial regularity assumptions. The already proved
natural-cutoff comparison applies to the literal covered preceding factor.
Only its strictly earlier measurable and numerical fields are consumed.

Consumer: the leading one-fifth budget in the actual Proposition 6.1
induction. The covered-minus-finite-tree numerical payment is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule MeasureTheory
open Section14ActualCompletePointwiseCoveredNativeRecursion
open BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal NNReal

noncomputable section

private theorem covered_nativeGridTime_real (p : Proposition325Parameters) (k : ℕ) :
    BlueprintNativeLayerRecursion.nativeGridTime p k =
      (k : ℝ) * (p.tau.val : ℝ) := by
  simp [BlueprintNativeLayerRecursion.nativeGridTime]

/-- Original data produce the same q for every physical natural cutoff and
the literal covered factors. Before at previous+1 supplies only previous;
no current error, rate, tail or target comparison is assumed. -/
theorem theoremOneClassical_exists_sameRepresentative_actualCovered_leadingComparison
    (d : ℕ) (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (T beta A B₀ : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta) :
    let N := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d
    let J := N + (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∃ epsilon₀ : {L : ℕ // L₀ ≤ L} → ℝ,
      (∀ L, 0 < epsilon₀ L) ∧
      ∀ (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
        FiniteIntervalClassicalBoltzmannSolution T f₀ f →
        maxwellianEssSupBound beta A f T →
        Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀ →
        ∃ q : TimeDependentDensity d,
          FiniteIntervalClassicalBoltzmannSolution T f₀ q ∧
          Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d =>
            q p.1.val p.2) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            (∀ v : Velocity d, Continuous (fun x : Position d => q s (x, v))) ∧
            (∀ v : Velocity d, ∀ᵐ x : Position d ∂volume, q s (x, v) = f s (x, v)) ∧
            bolNorm beta (q s) ≤ N ∧ totalMass (q s) = 1) ∧
          (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
            DifferentiableAt ℝ (fun x : Position d => (q s (x, z.2)).toReal) z.1) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
              ‖gradient (fun x : Position d => (q s (x, z.2)).toReal) z.1‖) ≤ J) ∧
          ∀ L : {L : ℕ // L₀ ≤ L}, ∀ p : Proposition325Parameters,
          p.DimensionCompatible d → p.L = L.val → p.epsilon ≤ epsilon₀ L →
          (L.val : ℝ) * (p.tau.val : ℝ) ≤ T →
          ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
            (finite : ∀ phase, f₀ phase ≠ ⊤) (previous : ℕ),
          ActualCoveredProposition61Before p hd two f₀ finite beta q (previous + 1) →
          let count := section14PaperTreeOrderCount (p.Lambda (previous + 1) : ℝ)
          bolNormReal (Boltzmann.layerBeta p.L beta (previous + 1)) (fun phase =>
            section14FinitePositiveTreeApproximation count p.epsilon p.tau (p.tau.val : ℝ)
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f₀ finite previous).1
              (freeTransport (-(p.tau.val : ℝ)) phase) -
            (q (BlueprintNativeLayerRecursion.nativeGridTime p (previous + 1)) phase).toReal) ≤
            ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d (previous + 1) / 5) := by
  intro N J
  have hJ : J ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d,
      ENNReal.mul_ne_top (by simp)
        (theoremOneSpatialIncrementBolCoefficient_ne_top beta T A B₀ d)⟩
  obtain ⟨L₀, hL₀, budget⟩ := section14_exists_uniform_actualNative_leading_comparison
    d hd T beta hbeta J hJ
  choose epsilon₀ positive approximation using
    (fun L : {L : ℕ // L₀ ≤ L} => budget L.val L.property)
  refine ⟨L₀, hL₀, epsilon₀, positive, ?_⟩
  intro f₀ f solution bound regularity
  obtain ⟨_hC, q, _finiteQ, joint, props, _qtime, _initial, _duhamel, _AEgradient,
      classical, _gradientMeas, _gradientSpec, _finiteJ, differentiable, jointBound, _field⟩ :=
    theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  refine ⟨q, classical, joint, ?_, differentiable, fun s hs => (jointBound s hs).1, ?_⟩
  · intro s hs
    exact ⟨(props s hs).2.1, (props s hs).2.2.1,
      (props s hs).2.2.2.2.2.1, (props s hs).2.2.2.2.2.2.2⟩
  · intro L p compatible sameLayers small timeBudget two finite previous earlier count
    have inRange : previous + 1 ≤ L.val := by
      simpa only [sameLayers] using earlier.ell_le
    have error : bolNormReal (Boltzmann.layerBeta L.val beta previous) (fun phase =>
        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f₀ finite previous).1 phase -
        (q ((previous : ℝ) * (p.tau.val : ℝ)) phase).toReal) ≤
        ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta L.val d previous) := by
      simpa only [sameLayers, covered_nativeGridTime_real] using
        earlier.bound previous (Nat.lt_succ_self previous)
    have compared := approximation L p compatible sameLayers small timeBudget
      (f₀ : NonnegativePhaseDensity d) q classical joint
      (fun s hs => (props s hs).2.1) differentiable (fun s hs => (jointBound s hs).1)
      previous inRange
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f₀ finite previous).1
      (earlier.measurable previous (Nat.lt_succ_self previous)) error
    simpa only [sameLayers, covered_nativeGridTime_real] using compared

end
end Boltzmann.Main
