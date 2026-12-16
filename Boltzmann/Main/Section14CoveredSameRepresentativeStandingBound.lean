module

public import Boltzmann.Main.Section14ActualCoveredNativeLeadingComparison

/-!
# The standing Bol bound on the SAME covered leading-comparison q

Source: locked arXiv:2408.07818v3, complete printed pages 5--7, the norm
(1.15) and the standing bound (1.29).

The contract, the covered Before/Through positions and the (14.27)
leading one-fifth field all concern ONE same solution `q`. The existing
`theoremOneClassical_exists_sameRepresentative_actualCovered_leadingComparison`
already constructs that `q` with its solution properties, its leading
comparison and the pointwise norm inequality `bolNorm beta (q s) ≤ N`.
Since `BolNormBounded beta f B` is exactly `bolNorm beta f ≤ ofReal B`
and the spatial-essential density coefficient is finite, the standing
(1.29)-shaped bound follows for the SAME `q` at every admitted time.

This module only repackages that existing existential with the added
conjunct; it changes no premise, no constant and no threshold order, and
it asserts nothing about the original density's exceptional point values.
It supersedes the standalone pointwise-Duhamel representative packaging,
which had no same-q guarantee and no consumer.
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

/-- The same-representative leading comparison with the standing
(1.15)-norm bound on the SAME `q` at every admitted time. Every field
of the existing package is retained verbatim; the bound is the real
value of the existing spatial-essential density coefficient. -/
theorem theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison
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
          (∀ L : {L : ℕ // L₀ ≤ L}, ∀ p : Proposition325Parameters,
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
            ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d (previous + 1) / 5)) ∧
          ∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t) N.toReal := by
  intro N J
  obtain ⟨L₀, hL₀, epsilon₀, hpos, producer⟩ :=
    theoremOneClassical_exists_sameRepresentative_actualCovered_leadingComparison
      d hd hcover T beta A B₀ hT hbeta
  refine ⟨L₀, hL₀, epsilon₀, hpos, fun f₀ f solution maxwellian regularity => ?_⟩
  obtain ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, hleading⟩ :=
    producer f₀ f solution maxwellian regularity
  refine ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, hleading, fun t ht => ?_⟩
  have hN : ENNReal.ofReal N.toReal = N :=
    ENNReal.ofReal_toReal (theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d)
  show bolNorm beta (q t) ≤ ENNReal.ofReal N.toReal
  rw [hN]
  exact (hprops t ht).2.2.1

end

end Boltzmann.Main
