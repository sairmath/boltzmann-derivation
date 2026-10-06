module

public import Boltzmann.Main.Proposition61CoveredClosureOfPieceRates
public import Boltzmann.Estimates.LatticeBallsCoverDimension

/-!
# The covered Proposition 6.1 closure from the contextual piece-rates

Locked arXiv:2408.07818v3: Definition 1.6 (the layering `tau = t_fin / L` and
`Gamma = Gamma(d)` fixed before `epsilon`), Proposition 6.1, and Section 14
(the induction on `ell`, the split `g = f((ell - 1) tau) + g_rem` of (14.29),
the (14.27) leading and the (14.28) sub-leading budgets).

The published closure
`theoremOneClassical_exists_sameRepresentative_coveredThrough_of_piece_rates`
takes its two piece-rate premises for EVERY parameter block and EVERY initial
density: no smallness of `epsilon` or `tau`, no regularity of `f0`, no solution
`q` and no induction hypothesis. The paper proves the two (14.28) pieces only
inside the layer induction, with all of these available. This module restates
the two premises in that context and reruns the same induction.

## What is proved

* `coveredResidualPieceBound`, `coveredSubleadingPieceBound`: named definitions
  of the two literal premise inequalities of the published closure (left sides
  unchanged, right sides `2 eps^theta_ell / 5`).
* `CoveredP61ContextualPieceRates d Gamma hd T beta A B0`: both bounds at every
  layer `1 ≤ ell ≤ L` satisfying the strict induction hypothesis
  `ActualCoveredProposition61Before`, for dimension-compatible blocks with
  `p.Gamma = Gamma`, `p.L = L ≥ L1`, `p.epsilon ≤ epsilon1 L` (the threshold is
  chosen after `L`) and the horizon `L tau ≤ T`, for every initial law with
  the classical initial regularity and every solution `q` with the standing
  Bol bound.
* `theoremOneClassical_exists_sameRepresentative_coveredThrough_of_contextualPieceRates`:
  the published closure's conclusion, with `p.Gamma = Gamma` added to the
  terminal Through quantifier, from the contextual piece-rates. The leading
  field and the induction are reused verbatim; the thresholds are merged
  (`max L0 L1`, `min (epsilon0 L) (epsilon1 L)`); the induction's `Before`, the
  representative `q`, its solution property and its standing bound are passed
  into the piece-rates. The lattice-cover premise is discharged by
  `latticeBallsCover_all_dimensions`.

## Nonclaims

The contextual piece-rates are not proved here; they remain the only analytic
input (the (14.28) sub-leading rate). No numerical rate is produced. The
published closure and every other module are unchanged; this module is
additive.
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

/-- The covered leading own-root residual piece-rate at one layer: the literal
`residualRate` premise of
`theoremOneClassical_exists_sameRepresentative_coveredThrough_of_piece_rates`
(and of `covered_subleading_field_of_piece_rates`) at the block `p`, the
initial law `f0` and the layer `ell`. -/
def coveredResidualPieceBound {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) : Prop :=
  Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
      (fun phase =>
        (4 * ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
          1) : ℝ≥0∞) *
          Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
            phase) ≤
    ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)

/-- The sub-leading own-root whole-Q class-sum piece-rate at one layer: the
literal `subleadingRate` premise of
`theoremOneClassical_exists_sameRepresentative_coveredThrough_of_piece_rates`
(and of `covered_subleading_field_of_piece_rates`) at the block `p`, the
initial law `f0` and the layer `ell`. The two layer-range proofs are carried
only to keep the signature of `coveredResidualPieceBound`. -/
def coveredSubleadingPieceBound {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta : ℝ) (ell : ℕ) (_positive : 1 ≤ ell) (_bounded : ell ≤ p.L) : Prop :=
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
    ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)

/-- **The contextual Proposition 6.1 piece-rates** (the (14.28) sub-leading
rate in the paper's context). For the fixed `Gamma`: a layer bound `L1` and a
threshold `epsilon1 L` chosen after the layer count, such that for every
dimension-compatible block with `p.L = L`, `p.Gamma = Gamma`,
`p.epsilon ≤ epsilon1 L` and the horizon `L tau ≤ T`, every initial law with the
classical initial regularity, every solution `q` with the standing Bol bound,
and every layer `ell` at which the strict induction hypothesis holds for the
same `q`, both piece bounds hold. -/
def CoveredP61ContextualPieceRates (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          coveredResidualPieceBound p hd two f0 finite beta ell positive bounded ∧
            coveredSubleadingPieceBound p hd two f0 finite beta ell positive bounded

/-- **The terminal covered Proposition 6.1 from the contextual piece-rates.**
The conclusion of
`theoremOneClassical_exists_sameRepresentative_coveredThrough_of_piece_rates`
with `p.Gamma = Gamma` added to the terminal Through quantifier: the same
leading-comparison representative `q` with every field of the
same-representative standing-bound package, and the covered Through at the last
layer. The thresholds are the merged ones (`max L0 L1`,
`min (epsilon0 L) (epsilon1 L)`). -/
theorem theoremOneClassical_exists_sameRepresentative_coveredThrough_of_contextualPieceRates
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B₀ : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta)
    (rates : CoveredP61ContextualPieceRates d Gamma hd T beta A B₀) :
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
          p.DimensionCompatible d → p.L = L.val → p.Gamma = Gamma → p.epsilon ≤ epsilon₀ L →
          (L.val : ℝ) * (p.tau.val : ℝ) ≤ T →
          ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
            (finite : ∀ phase, f₀ phase ≠ ⊤),
          ActualCoveredProposition61Through p hd two f₀ finite beta q p.L := by
  intro N J
  obtain ⟨L₀, hL₀, epsilon₀, hpos, producer⟩ :=
    theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison
      d hd (latticeBallsCover_all_dimensions d) T beta A B₀ hT hbeta
  obtain ⟨L₁, _hL₁, epsilon₁, hpos₁, contextual⟩ := rates
  refine ⟨max L₀ L₁, lt_of_lt_of_le hL₀ (le_max_left _ _),
    fun L => min (epsilon₀ ⟨L.1, (le_max_left _ _).trans L.2⟩)
      (epsilon₁ ⟨L.1, (le_max_right _ _).trans L.2⟩),
    fun L => lt_min (hpos _) (hpos₁ _), fun f₀ f solution maxwellian regularity => ?_⟩
  obtain ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, hleading, hstanding⟩ :=
    producer f₀ f solution maxwellian regularity
  refine ⟨q, hsolution, hjoint, hprops, hdiff, hgrad, ?_, hstanding, ?_⟩
  · intro L p compatible pL small horizon two finite previous before
    exact hleading ⟨L.1, (le_max_left _ _).trans L.2⟩ p compatible pL
      (small.trans (min_le_left _ _)) horizon two finite previous before
  · intro L p compatible pL sameGamma small horizon two finite
    have rate : Boltzmann.Estimates.CoveredProposition61RateInterface p hd two f₀ finite beta q := {
      leading := fun ell _positive _bounded before => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell ≠ 0)
        exact hleading ⟨L.1, (le_max_left _ _).trans L.2⟩ p compatible pL
          (small.trans (min_le_left _ _)) horizon two finite n before
      subleading := fun ell positive bounded before => by
        obtain ⟨residual, subleading⟩ :=
          contextual ⟨L.1, (le_max_right _ _).trans L.2⟩ p compatible pL sameGamma
            (small.trans (min_le_right _ _)) horizon two f₀ finite q regularity hsolution
            hstanding ell positive bounded before
        exact Boltzmann.Main.covered_subleading_field_of_piece_rates p hd two f₀ finite beta ell
          positive bounded residual subleading }
    exact Boltzmann.Estimates.coveredThrough_last_of_rateInterface p hd two f₀ finite beta q
      hsolution rate

end

end Boltzmann.Main
