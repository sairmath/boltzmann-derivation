module

public import Boltzmann.Main.Section14CoveredSameRepresentativeStandingBound
public import Boltzmann.Main.Proposition61CoveredSubleadingPieceRates
public import Boltzmann.Main.Proposition61ActualCoveredLayerInduction

/-!
# The actual covered Proposition 6.1 closure modulo the two piece-rates

Source: locked arXiv:2408.07818v3, Section 14, the Proposition 6.1
induction with the (14.27) leading budget and the (14.28) sub-leading
rate.

This capstone assembles the three delivered pieces into the terminal
covered Proposition 6.1:

* the SAME representative `q` with its solution properties, standing
  Bol bound and (14.27) leading comparison, from
  `theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison`;
* the (14.27) leading field of the rate interface, read off that same
  package (the leading one-fifth is CONNECTED, no longer open);
* the (14.28) subleading field, assembled by
  `covered_subleading_field_of_piece_rates` from the two named
  piece-rates (the covered leading own-root residual rate and the
  subleading own-root whole-Q class-sum rate), which remain explicit
  hypotheses here;

and runs the layer induction of
`coveredThrough_last_of_rateInterface`. The numerical thresholds are the
leading comparison's own; the two piece-rates are the only remaining
obligations (upstream RATE). No numerical rate, no tail and no
Proposition 6.1 closure is claimed without them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- The terminal actual covered Proposition 6.1 for the same
leading-comparison representative, from the two named piece-rates.
Every field of the same-representative standing-bound package is
retained verbatim; the added conjunct is the terminal covered
Proposition 6.1 through the last layer. -/
theorem theoremOneClassical_exists_sameRepresentative_coveredThrough_of_piece_rates
    (d : ℕ) (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (T beta A B₀ : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta)
    (residualRate : ∀ (p : Proposition325Parameters), p.DimensionCompatible d →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (fun phase =>
            (4 * ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
              1) : ℝ≥0∞) *
              Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
                (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
                phase) ≤
          ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5))
    (subleadingRate : ∀ (p : Proposition325Parameters), p.DimensionCompatible d →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (ell : ℕ) (_positive : 1 ≤ ell) (_bounded : ell ≤ p.L),
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
          (fun phase =>
            ∑' cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell,
              if supported : (Quotient.out cls).1.data.IsFull ∧
                  (Quotient.out cls).1.data.incidence.linkCount = 0 then
                if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
                  if (Quotient.out cls).1.data.incidence.recollisionNumber
                        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda ell then 0 else
                    let M := Quotient.out cls
                    let root := (actualFNativePaperGeometry ⟨p.Lambda ell, p.Gamma⟩ ell).rooted
                      M supported hasAtom
                    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                      ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
                            (ell - 1)).1 state|
                        ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                          p.epsilon
                          (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (p.tau.1 : ℝ))) phase)
                else 0
              else 0) ≤
          ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)) :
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
          (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t) N.toReal) ∧
          ∀ L : {L : ℕ // L₀ ≤ L}, ∀ p : Proposition325Parameters,
          p.DimensionCompatible d → p.L = L.val → p.epsilon ≤ epsilon₀ L →
          (L.val : ℝ) * (p.tau.val : ℝ) ≤ T →
          ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
            (finite : ∀ phase, f₀ phase ≠ ⊤),
          ActualCoveredProposition61Through p hd two f₀ finite beta q p.L := by
  intro N J
  obtain ⟨L₀, hL₀, epsilon₀, hpos, producer⟩ :=
    theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison
      d hd hcover T beta A B₀ hT hbeta
  refine ⟨L₀, hL₀, epsilon₀, hpos, fun f₀ f solution maxwellian regularity => ?_⟩
  obtain ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, hleading, hstanding⟩ :=
    producer f₀ f solution maxwellian regularity
  refine ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, hleading, hstanding, ?_⟩
  intro L p compatible pL small horizon two finite
  have rate : Boltzmann.Estimates.CoveredProposition61RateInterface p hd two f₀ finite beta q := {
    leading := fun ell _positive _bounded before => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell ≠ 0)
      exact hleading L p compatible pL small horizon two finite n before
    subleading := fun ell positive bounded _before =>
      Boltzmann.Main.covered_subleading_field_of_piece_rates p hd two f₀ finite beta ell
        positive bounded
        (residualRate p compatible two f₀ finite ell positive bounded)
        (subleadingRate p compatible two f₀ finite ell positive bounded) }
  exact Boltzmann.Estimates.coveredThrough_last_of_rateInterface p hd two f₀ finite beta q
    hsolution rate

end

end Boltzmann.Main
