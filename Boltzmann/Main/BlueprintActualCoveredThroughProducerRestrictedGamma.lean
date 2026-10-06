module

public import Boltzmann.Main.Proposition61CoveredClosureOfContextualPieceRates
public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

/-!
# The restricted, Gamma-indexed named covered Proposition 6.1 producer

Locked arXiv:2408.07818v3: Definition 1.6 (the layering `tau = t_fin / L`, the
horizon `L tau = t_fin ≤ T` and `Gamma = Gamma(d)` fixed before `epsilon`),
Proposition 6.1 and its proof in Section 14, and the Theorem 1 assembly of
printed p. 62.

The published named producer `NamedActualCoveredThroughProducer` asks for the
covered Through at EVERY parameter block with `p.L = L` and
`p.epsilon ≤ epsilon0 L`: any layer width `tau`, any `Gamma`, and times beyond
the solution interval. The paper proves Proposition 6.1 only on its own domain,
and the Theorem 1 assembly uses the producer only at the terminal context
block, which is dimension-compatible, has `Gamma` equal to the fixed scale and
lies inside the horizon. The head below is restricted to that domain.

## What is proved

* `NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0`:
  the named covered P6.1 head with the Through quantifier restricted to
  `parameters.DimensionCompatible d`, `parameters.Gamma = Gamma` and the
  horizon `nativeGridTime parameters parameters.L ≤ T`. Everything else
  (thresholds, the representative `q`, its slice measurability, its slice
  a.e. equality with the given solution and its standing bound) is the
  published head's.
* `namedActualCoveredThroughProducerRestrictedGamma_of_named`: the published
  head implies the restricted one, for every `Gamma`.
* `namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates`:
  the restricted head from the contextual piece-rates
  (`CoveredP61ContextualPieceRates`), through the variant closure
  `theoremOneClassical_exists_sameRepresentative_coveredThrough_of_contextualPieceRates`.
  The joint measurability of the representative gives slice measurability
  (composition with `Prod.mk t`); its per-velocity a.e. equality with the
  given solution gives the slice a.e. equality on the product phase volume
  (`Measure.ae_ae_comm`, `Measure.ae_prod_iff_ae_ae`); the horizon is the closure's
  `L tau ≤ T` read through `nativeGridTime`.

## Nonclaims

The contextual piece-rates are not proved here, so neither head is produced
outright. The published heads and every other module are unchanged; this
module is additive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open scoped ENNReal NNReal

noncomputable section

/-- The named covered P6.1 producer RESTRICTED to the paper's domain: the
published `NamedActualCoveredThroughProducer` with the Through quantifier
ranging only over dimension-compatible blocks with `parameters.Gamma = Gamma`
inside the horizon `nativeGridTime parameters parameters.L ≤ T`. -/
def NamedActualCoveredThroughProducerRestrictedGamma (d Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ) : Prop :=
  ∃ L0 : ℕ, 1 ≤ L0 ∧ ∃ epsilon0 : {L : ℕ // L0 ≤ L} → ℝ,
    (∀ L, 0 < epsilon0 L) ∧
    ∀ (f0 : OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
      Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
      FiniteIntervalClassicalBoltzmannSolution T f0 f →
      Boltzmann.Main.maxwellianEssSupBound beta A f T →
      ∃ q : TimeDependentDensity d,
        FiniteIntervalClassicalBoltzmannSolution T f0 q ∧
        (∀ t ∈ paperSolutionTimeInterval T, Measurable (q t)) ∧
        (∀ t ∈ paperSolutionTimeInterval T, q t =ᵐ[volume] f t) ∧
        (∀ t ∈ paperSolutionTimeInterval T,
          BolNormBounded beta (q t)
            (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) ∧
        ∀ (L : {L : ℕ // L0 ≤ L}) (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L.1 →
          parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 L →
          nativeGridTime parameters parameters.L ≤ T →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (finite : ∀ phase, f0 phase ≠ ⊤),
            ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L

/-- The published named covered P6.1 head implies the restricted one: the
restriction only drops blocks from the Through quantifier. -/
theorem namedActualCoveredThroughProducerRestrictedGamma_of_named
    {d : ℕ} (Gamma : ℕ) {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (producer : NamedActualCoveredThroughProducer d hd T beta A B0) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 := by
  obtain ⟨L0, hL0, epsilon0, hpos, choose⟩ := producer
  refine ⟨L0, hL0, epsilon0, hpos, fun f0 f regularity solution maxwellian => ?_⟩
  obtain ⟨q, hsolution, hmeasurable, hAE, hstanding, through⟩ :=
    choose f0 f regularity solution maxwellian
  exact ⟨q, hsolution, hmeasurable, hAE, hstanding,
    fun L parameters _compatible pL _sameGamma small _horizon two finite =>
      through L parameters pL small two finite⟩

/-- **The slice bridge**: the contextual piece-rates give the restricted,
Gamma-indexed named covered P6.1 producer. The representative is the one of
the variant closure; its joint measurability gives slice measurability, and
its per-velocity a.e. equality with the given solution gives the slice a.e.
equality on the product phase volume. -/
theorem namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates
    (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta)
    (rates : CoveredP61ContextualPieceRates d Gamma hd T beta A B0) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 := by
  obtain ⟨L0, hL0, epsilon0, hpos0, producer⟩ :=
    theoremOneClassical_exists_sameRepresentative_coveredThrough_of_contextualPieceRates
      d Gamma hd T beta A B0 hT hbeta rates
  refine ⟨L0, hL0, epsilon0, hpos0, fun f0 f regularity solution maxwellian => ?_⟩
  obtain ⟨q, hsolution, hjoint, hprops, _hdiff, _hgrad, _hleading, hstanding, hthrough⟩ :=
    producer f0 f solution maxwellian regularity
  have slice : ∀ t ∈ paperSolutionTimeInterval T, Measurable (q t) := by
    intro t ht
    have composed := hjoint.comp
      (measurable_prodMk_left (β := PhasePoint d)
        (x := (⟨t, ht⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T})))
    exact composed
  refine ⟨q, hsolution, slice, ?_, hstanding, ?_⟩
  · intro t ht
    have fMeasurable : Measurable (f t) := solution.measurable_on_interval t ht
    have equalSet : MeasurableSet {x : Position d × Velocity d |
        q t (x.1, x.2) = f t (x.1, x.2)} :=
      measurableSet_eq_fun (slice t ht) fMeasurable
    have perVelocity : ∀ᵐ v : Velocity d ∂volume, ∀ᵐ x : Position d ∂volume,
        q t (x, v) = f t (x, v) :=
      Filter.Eventually.of_forall (hprops t ht).2.1
    have perPosition : ∀ᵐ x : Position d ∂volume, ∀ᵐ v : Velocity d ∂volume,
        q t (x, v) = f t (x, v) :=
      (Measure.ae_ae_comm (p := fun x v => q t (x, v) = f t (x, v)) equalSet).mpr perVelocity
    show ∀ᵐ z ∂(volume : Measure (Position d × Velocity d)), q t z = f t z
    exact (Measure.ae_prod_iff_ae_ae (p := fun z : Position d × Velocity d => q t z = f t z)
      equalSet).mpr perPosition
  · intro L parameters compatible pL sameGamma small horizon two finite
    apply hthrough L parameters compatible pL sameGamma small _ two finite
    have h : nativeGridTime parameters parameters.L ≤ T := horizon
    rw [pL] at h
    unfold nativeGridTime at h
    rwa [NNReal.coe_mul, NNReal.coe_natCast] at h

end

end Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
