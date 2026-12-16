module

public import Boltzmann.Estimates.Section92ActualNinePointTwoAssembly
public import Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB

/-!
# The final Section 9.2 assembly with unpaid good empty ends

Locked arXiv:2408.07818v3: Definition 9.4(2b), (3f) (printed pp. 83–84), the count (9.54) and
the proof of Proposition 6.2 assuming Proposition 9.7, with (9.51)–(9.53) (pp. 84–85), the
velocity cut of p. 86, the dyadic end radii (9.67)–(9.71) (p. 88), the per-sector bound (9.75)
and its combination (9.80) (p. 89), the per-leaf (9.81), the paragraph after it and Part 6
(p. 90), and Definition 7.1 (p. 62).

By Definition 9.4(3f) every empty end in an initial link is good, but the integral produces one
`ε^υ` per initial LINK: an atom-free initial-link tree (`k` empty ends, `k - 1` links) has `k`
good ends and `k - 1` gains. The per-leaf bound therefore carries the epsilon exponent
`υ (#good - u) - (d - 1) #bad`, `u` the number of unpaid ends of the leaf (one per such tree),
and the named input `CappedLeafSumInput` of `Section92ActualNinePointTwoAssembly` is false for
such leaves. This module restates the final assembly with the deficit and absorbs it at the
final scalar payment (`Section92ActualLinkDeficitAbsorptionB`): (9.51) with the FULL `#good` is
still used, the other half of the good gain pays the logarithms of `#good - 2u`, and the
logarithms of `2u` are charged to `ρ` (`2u ≤ #good`, `2u ≤ ρ`), which only raises the
class-rate logarithmic exponent from `K + C*` to `2K + C*` (fixed after the layer count, before
the payment width, as the published head requires).

## What is proved

* `CappedLeafSumDeficitAt`, `CappedLeafSumDeficitInput`: `CappedLeafSumAt` / `CappedLeafSumInput`
  with the same quantifiers, in the same order, and the same constants, except that after the
  schedule and before the end radii a per-leaf deficit `unpaid` with `2 unpaid ≤ #good` and
  `2 unpaid ≤ ρ` is chosen, and the epsilon exponent of a leaf is
  `υ (#good - unpaid) - (d - 1) #bad`; the logarithm keeps the FULL `#good`.
  `cappedLeafSumDeficitInput_of_cappedLeafSumInput`: the old input is the case `unpaid = 0`.
* `normalized_originalPlus_le_leafScalarDeficit_sum_of_capped` and its threshold form
  `normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt`: the dyadic summation of the end
  radii, the crude velocity tail and the floor of one leaf scalar, with the deficit scalars
  `leafScalarDeficit`. The floor argument is unchanged: the deficit scalar is at least the
  paper's scalar (`leafScalar_le_leafScalarDeficit`), whose epsilon exponent is at most `υ m`
  (`leafExponent_le_upsilon_mul_atomCount`); one more logarithm still doubles it
  (`two_mul_leafScalarDeficit_le`).
* `RegularCandidateLeafSumDeficit`, `LaterErrorCandidateLeafSumDeficitOn`,
  `FirstErrorCandidateLeafSumDeficitOn`: the three per-candidate (9.81) leaf sums with a per-leaf
  deficit carrying the two side conditions; `candidateLeafSumsDeficit_of_capped` produces them at
  the nonempty roots.
* `UniformActualCandidateLeafSumProducerBoundedDeficit` (the quantifier order of
  `UniformActualCandidateLeafSumProducerBounded`) and
  `uniformActualCandidateLeafSumProducerBoundedDeficit_of_inputs` from
  `NinePointTwoPerLeafInputsBoundedDeficit` (the (9.54) fields of
  `NinePointTwoPerLeafInputsBounded`).
* `rooted_le_of_normalizedErrorOutput_deficit`: the `F^err` scalar payment with deficits (the
  pattern of `rooted_le_of_normalizedErrorOutput`, with `rooted_leafSum_le_classRate_deficit`).
* `uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficit`: the deficit
  producer yields the SAME published head `UniformActualImageCandidateRateProducerScaledPositive`
  as the route without deficit, with class-rate constants `leafSumClassRates C (2K) C* C13 D`.
* `theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputs`: Theorem 1 from the
  deficit inputs and the two other named producers (the named producers of
  `theoremOneClassicalExplicitRateStatement_of_ninePointTwoInputs`, with the sector input
  `CappedLeafSumDeficitInput`).
* The routes without deficit are special cases:
  `ninePointTwoPerLeafInputsBoundedDeficit_of_bounded`,
  `uniformActualCandidateLeafSumProducerBoundedDeficit_of_bounded`.

## Nonclaims

None of the named inputs (`CappedLeafSumDeficitInput`, the (9.54) counts `Eq954RegularInput`,
`Eq954ErrorInputOn`, the covered through producer, the Proposition 6.3 producer) is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualCandidateLeafSum Section92ActualNinePointTwoAssembly
open Section92ActualLinkDeficitAbsorptionB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The deficit leaf scalar -/

section Numeric

/-- The deficit scalar is the paper's scalar times `ε^(-υ u)`. -/
theorem leafScalarDeficit_eq_leafScalar_mul (d : ℕ) {epsilon : ℝ} (epsilonPositive : 0 < epsilon)
    (C K Delta : ℝ) (m rho good bad unpaid : ℕ) :
    leafScalarDeficit d epsilon C K Delta m rho good bad unpaid =
      leafScalar d epsilon C K Delta m rho good bad *
        epsilon ^ (-(upsilon d * (unpaid : ℝ))) := by
  have split : epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) =
      epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) *
        epsilon ^ (-(upsilon d * (unpaid : ℝ))) := by
    rw [← Real.rpow_add epsilonPositive]
    congr 1
    ring
  unfold leafScalarDeficit leafScalar
  rw [split]
  ring

/-- **The deficit scalar is at least the paper's scalar** for `0 < ε ≤ 1`. -/
theorem leafScalar_le_leafScalarDeficit {d : ℕ} {epsilon C K Delta : ℝ} {m rho good bad : ℕ}
    (unpaid : ℕ) (epsilonPositive : 0 < epsilon) (epsilonOne : epsilon ≤ 1)
    (CDeltaNonnegative : 0 ≤ C * Delta) :
    leafScalar d epsilon C K Delta m rho good bad ≤
      leafScalarDeficit d epsilon C K Delta m rho good bad unpaid := by
  rw [leafScalarDeficit_eq_leafScalar_mul d epsilonPositive]
  have scalarNonnegative : 0 ≤ leafScalar d epsilon C K Delta m rho good bad := by
    unfold leafScalar
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg epsilonPositive.le _)) (pow_nonneg CDeltaNonnegative m)
  have exponentNonpositive : -(upsilon d * (unpaid : ℝ)) ≤ 0 := by
    have product := mul_nonneg (upsilon_nonneg' d) (Nat.cast_nonneg (α := ℝ) unpaid)
    linarith
  have one : 1 ≤ epsilon ^ (-(upsilon d * (unpaid : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos epsilonPositive epsilonOne exponentNonpositive
  calc leafScalar d epsilon C K Delta m rho good bad =
        leafScalar d epsilon C K Delta m rho good bad * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left one scalarNonnegative

/-- **One more logarithm doubles the deficit scalar**: for `2 ≤ |log ε|` and `1 ≤ ρ`,
`2 · leafScalarDeficit(K) ≤ leafScalarDeficit(K + 1)`. -/
theorem two_mul_leafScalarDeficit_le {d : ℕ} {epsilon C K Delta : ℝ} {m rho good bad unpaid : ℕ}
    (epsilonPositive : 0 < epsilon) (logTwo : 2 ≤ |Real.log epsilon|) (rhoOne : 1 ≤ rho)
    (CDeltaNonnegative : 0 ≤ C * Delta) :
    2 * leafScalarDeficit d epsilon C K Delta m rho good bad unpaid ≤
      leafScalarDeficit d epsilon C (K + 1) Delta m rho good bad unpaid := by
  rw [leafScalarDeficit_eq_leafScalar_mul d epsilonPositive,
    leafScalarDeficit_eq_leafScalar_mul d epsilonPositive, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (two_mul_leafScalar_le epsilonPositive logTwo rhoOne CDeltaNonnegative)
    (Real.rpow_nonneg epsilonPositive.le _)

/-- The capped (9.81) leaf term with a deficit, its dyadic end factor and the empty-end
logarithms are the deficit scalar at the constant `C₀ · D` and the exponent `K₀ + k`. -/
theorem leafTerm_mul_eq_leafScalarDeficit (d : ℕ) {epsilon : ℝ}
    (logPositive : 0 < |Real.log epsilon|) (C₀ D K₀ k Delta : ℝ) (m rho good bad unpaid : ℕ) :
    |Real.log epsilon| ^ (K₀ * ((rho : ℝ) + (good : ℝ))) *
        epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
        (C₀ * Delta) ^ m *
        (D ^ m * |Real.log epsilon| ^ (k * ((rho : ℝ) + (good : ℝ)))) =
      leafScalarDeficit d epsilon (C₀ * D) (K₀ + k) Delta m rho good bad unpaid := by
  unfold leafScalarDeficit
  rw [show (K₀ + k) * ((rho : ℝ) + (good : ℝ)) =
      K₀ * ((rho : ℝ) + (good : ℝ)) + k * ((rho : ℝ) + (good : ℝ)) by ring,
    Real.rpow_add logPositive]
  ring

end Numeric

/-! ## The error-family scalar payment with deficits -/

section OutputPayment

open BlueprintClassIntegralRateContract Section92DiscreteInterpolation

/-- **The normalized `F^err` families with deficits**: an actual normalized-error
Proposition 9.7 Output, with a per-leaf deficit `unpaid leaf` (`2 · unpaid ≤ #good`,
`2 · unpaid ≤ ρ`) and the leaf-sum bound of the deficit scalars, pays the ingress root factor at
the error class rate with `K' = 2K + C*`; its error loss `C* · rootCard` is paid by the integer
root loss `D ≥ C*` (Part 6, p. 90). Only the Output's own (9.51), with the FULL `goodCount`, is
used. -/
theorem rooted_le_of_normalizedErrorOutput_deficit {source : InitialGainMolecule} {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ}
    {input : Proposition97NormalizedError.SourceInput source d epsilon}
    {outputConstants : Proposition97Qualified.Constants}
    (output : Proposition97NormalizedError.Output outputConstants input)
    {K epsilonZero : ℝ} (absorb : NumericAbsorptionDeficit d K epsilonZero)
    {C Delta : ℝ} (classRates : ClassIntegralRateConstants) (D : ℕ)
    (sameC : classRates.C = outputConstants.caseBase * C)
    (sameK : classRates.K = 2 * K + outputConstants.cStar)
    (sameThirteen : classRates.C13 = outputConstants.cThirteen)
    (sameD : classRates.D = (D : ℝ)) (payment : outputConstants.cStar ≤ (D : ℝ))
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < source.definition71Rho)
    (unpaid : Proposition97Qualified.Leaf output.word → ℕ)
    (deficitGood : ∀ leaf, 2 * unpaid leaf ≤
      Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
    (deficitRho : ∀ leaf, 2 * unpaid leaf ≤ source.definition71Rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ leaf : Proposition97Qualified.Leaf output.word,
      ENNReal.ofReal (leafScalarDeficit d epsilon C K Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
        (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))) :
    ENNReal.ofReal (epsilon ^ (Proposition97Qualified.rootCard source * (d - 1))) * I ≤
      ENNReal.ofReal (errorClassRate classRates d epsilon Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.rootCard source)) := by
  have estimate : ∀ leaf : Proposition97Qualified.Leaf output.word,
      (source.definition71Rho : ℝ) / outputConstants.cThirteen -
          outputConstants.cStar * (Proposition97Qualified.rootCard source : ℝ) ≤
        halfGainExponent d
          (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
          (Proposition97Qualified.rootCard source)
          (Proposition97Qualified.badCount output.word leaf) := by
    intro leaf
    have nineFiftyOne := output.estimate leaf
    unfold Proposition97NormalizedError.NineFiftyOne at nineFiftyOne
    unfold halfGainExponent
    rw [div_eq_inv_mul]
    exact nineFiftyOne
  have paid := rooted_leafSum_le_classRate_deficit hd absorb classRates sameC sameK sameThirteen
    (fun leaf => Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
    (fun leaf => Proposition97Qualified.badCount output.word leaf) unpaid
    epsilonPositive epsilonSmall logPositive deltaPositive deltaSmall CPositive rhoPositive
    outputConstants.cThirteen_pos payment output.leafCount estimate deficitGood deficitRho
    I leafSum
  unfold errorClassRate
  rw [sameD]
  exact paid

end OutputPayment

/-! ## The named sector input with deficits -/

section Inputs

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualWordComponentFactorB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- The capped (9.81) leaf bound with a deficit, at fixed constants and threshold: the per-width
part of `CappedLeafSumDeficitInput`. Exactly `CappedLeafSumAt` (same quantifiers, same order, same
constants), except that after the schedule and before the end radii a per-leaf deficit
`unpaid` is chosen with `2 · unpaid ≤ #good` and `2 · unpaid ≤ ρ`, and the epsilon exponent of a
leaf is `υ (#good - unpaid) - (d - 1) #bad`. The logarithm `|log ε| ^ (K₀ (ρ + #good))` keeps the
FULL `#good`. The deficit does not depend on the end radii: the dyadic summation reads one leaf
term for all of them. -/
def CappedLeafSumDeficitAt (d Gamma : ℕ) (hd : 2 ≤ d) (beta Bq C₀ : ℝ) (layers C954 : ℕ)
    (Cv K₀ : ℝ) (Delta : PositiveLayerWidth) (epsilon0 : ℝ) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
    p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L),
    (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
    1 ≤ source.definition71Rho →
  ∀ (output : PerLeafCore constants input)
    (_noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    ThirtyThreeBSeparatedOnRestrictionCore output →
    (∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf) →
  ∀ (q : TimeDependentDensity d) (ell : ℕ)
    (_before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
    (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
    (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
  ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
  ∃ unpaid : Leaf output.word → ℕ,
    (∀ leaf : Leaf output.word, 2 * unpaid leaf ≤ goodCount input output.word leaf ∧
      2 * unpaid leaf ≤ source.definition71Rho) ∧
  ∀ (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal
      (|Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) - (unpaid leaf : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
        ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)

/-- **Named input (i) with deficits: the per-leaf sector bound in the capped (9.81) form with
unpaid good empty ends.** The quantifiers and constants of `CappedLeafSumInput`: for the
solution's weight `β` and bound `Bq`, a per-atom constant `C₀ > 0` (before the layer count); for
the layer count, the (9.54) constant and the velocity cap `Cv ≥ 1`, a logarithmic exponent
`K₀ ≥ 0`; for every payment width below `1`, a threshold with `CappedLeafSumDeficitAt`. -/
def CappedLeafSumDeficitInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumDeficitAt d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0

/-- **The input without deficit is the case `unpaid = 0`.** -/
theorem cappedLeafSumDeficitInput_of_cappedLeafSumInput (d Gamma : ℕ) (hd : 2 ≤ d)
    (sector : CappedLeafSumInput d Gamma hd) : CappedLeafSumDeficitInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  obtain ⟨C₀, C₀Positive, perLayers⟩ := sector beta Bq betaPositive BqNonnegative
  refine ⟨C₀, C₀Positive, fun layers C954 Cv CvOne => ?_⟩
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers layers C954 Cv CvOne
  refine ⟨K₀, K₀Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilon0, positive0, cappedAt⟩ := perWidth Delta DeltaSmall
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule
  refine ⟨fun _ => 0, fun _ => ⟨by simp, by simp⟩, fun X one => ?_⟩
  refine (cappedAt p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source
    constants input capLayer member tau_same density_same rhoOne output noTwo separated count954
    q ell before highest T horizon solutionBound schedule X one).trans_eq
    (Finset.sum_congr rfl fun leaf _ => ?_)
  simp only [Nat.cast_zero, sub_zero]

end Inputs

/-! ## The full covered integral as a leaf sum of deficit scalars -/

section Assembly

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordGaussianAmplitude
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

variable {d : ℕ}

/-- **The normalized whole PLUS integral of one source as a leaf sum of deficit scalars**, from
a capped per-leaf bound with a deficit `unpaid` (the proof of
`normalized_originalPlus_le_leafScalar_sum_of_capped` with the deficit exponent). The original
PLUS magnitude is the covered payload of weight `0`; the dyadic end radii are summed
(`full_le_dyadic_capped_sum`, `5 · reserve ≤ β`), each leaf paying `endDyadicConstant ^ #ends`
by `endDyadicConstant_pow_le_leaf`; the velocity tail lies below the floor
`ε^{υ m} · min 1 (C Δ) ^ m` of the paper's scalar of one leaf (`tail_le_floor`,
`floor_le_leafScalar`, `leafExponent_le_upsilon_mul_atomCount`), hence below its deficit scalar
(`leafScalar_le_leafScalarDeficit`), which one more logarithm pays
(`two_mul_leafScalarDeficit_le`, `1 ≤ ρ`). A word without leaves has an empty variable space.
No side condition on `unpaid` is needed here. -/
theorem normalized_originalPlus_le_leafScalarDeficit_sum_of_capped
    (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {source : InitialGainMolecule} {family : Family} {constants : Constants}
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (Cv beta reserve S Bq C₀ K₀ Delta : ℝ) (C954 : ℕ)
    (betaPositive : 0 < beta) (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : 5 * reserve ≤ beta) (capRoom : S + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (DeltaPositive : 0 < Delta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (logTwo : 2 ≤ |Real.log p.epsilon|)
    (dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon|)
    (tailSmall : p.epsilon ≤ tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
      (min 1 (C₀ * dyadicFactor d reserve * Delta)))
    (lines : (source.molecule.data.incidence.lineCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (atoms : (source.molecule.data.incidence.atomCount : ℝ) ≤ |Real.log p.epsilon| ^ S)
    (rhoOne : 1 ≤ source.definition71Rho)
    (output : PerLeafCore constants input)
    (emptyEnds : ∀ leaf : Leaf output.word,
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence ≤
        C954 * (goodCount input output.word leaf + source.definition71Rho))
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (unpaid : Leaf output.word → ℕ)
    (capped : ∀ X : ↥source.molecule.data.incidence.endEdges → ℝ, (∀ edge, 1 ≤ X edge) →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ∑ leaf : Leaf output.word, ENNReal.ofReal
        (|Real.log p.epsilon| ^ (K₀ *
            ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
          p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
              (unpaid leaf : ℝ)) -
            ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
          (C₀ * Delta) ^ source.molecule.data.incidence.atomCount *
          ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
      (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) Delta
      source.molecule.data.incidence.atomCount source.definition71Rho
      (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 := p.epsilon_lt_one.le
  have logPositive : 0 < |Real.log p.epsilon| := by linarith
  have logOne : 1 ≤ |Real.log p.epsilon| := by linarith
  have DOne := one_le_dyadicFactor d reserve
  have CDeltaPositive : 0 < C₀ * dyadicFactor d reserve * Delta := by positivity
  have KNonnegative : 0 ≤ K₀ + 2 * (C954 : ℝ) := by positivity
  -- A word without leaves has an empty variable space.
  by_cases hasLeaf : Nonempty (Leaf output.word)
  swap
  · have emptyLeaf : IsEmpty (Leaf output.word) := not_nonempty_iff.mp hasLeaf
    have emptyState : IsEmpty
        (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) := by
      refine ⟨fun raw => ?_⟩
      obtain ⟨leaf, _, _⟩ := originalCell_existsUnique input output.word
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)
      exact emptyLeaf.false leaf
    rw [Measure.eq_zero_of_isEmpty (schedule.definition73ScheduledRegularJointMeasure
      input.presentations p.epsilon), lintegral_zero_measure, mul_zero]
    exact zero_le
  obtain ⟨leaf₀⟩ := hasLeaf
  -- The original PLUS magnitude is the covered payload, at most the payload of weight `0`.
  have plain : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ raw, coveredWeightedPlusPayload p hd two f0 finite input 0 raw
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon := by
    rw [original_plus_lintegral_eq_covered_payload p hd two f0 finite input tau_same density_same
      beta q ell before highest schedule]
    exact mul_le_mul_right (lintegral_mono fun raw =>
      coveredPlusPayload_le_weighted p hd two f0 finite input le_rfl raw) _
  -- The dyadic summation of the capped bound.
  have dyadic := full_le_dyadic_capped_sum p hd two f0 finite input Cv beta 0 reserve q ell
    before highest reservePositive reserveUpper (by linarith)
    (schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
      p.epsilon))
    (fun _ : Leaf output.word => (1 : ℝ≥0∞)) (fun _ => 1) (fun _ => 1)
    (fun leaf : Leaf output.word =>
      |Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
            (unpaid leaf : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * Delta) ^ source.molecule.data.incidence.atomCount)
    (fun leaf => by positivity)
    (fun X one => (capped X one).trans_eq (by simp only [one_mul, mul_one]))
  -- Each leaf pays its dyadic end factor.
  have perLeaf : ∀ leaf : Leaf output.word,
      (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf *
          ENNReal.ofReal (|Real.log p.epsilon| ^ (K₀ *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
            p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                (unpaid leaf : ℝ)) -
              ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
            (C₀ * Delta) ^ source.molecule.data.incidence.atomCount) *
          endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
          (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf *
          (fun _ : Leaf output.word => (1 : ℝ≥0∞)) leaf ≤
        ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf) (unpaid leaf)) := by
    intro leaf
    simp only [one_mul, mul_one]
    have ends := endDyadicConstant_pow_le_leaf output leaf reservePositive C954 (emptyEnds leaf)
      dyadicSmall
    have termNonnegative : 0 ≤ |Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
            (unpaid leaf : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * Delta) ^ source.molecule.data.incidence.atomCount := by positivity
    calc _ ≤ ENNReal.ofReal (|Real.log p.epsilon| ^ (K₀ *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
            p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                (unpaid leaf : ℝ)) -
              ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
            (C₀ * Delta) ^ source.molecule.data.incidence.atomCount) *
          ENNReal.ofReal (dyadicFactor d reserve ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ (2 * (C954 : ℝ) *
              ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ)))) :=
          mul_le_mul_right ends _
      _ = _ := by
          rw [← ENNReal.ofReal_mul termNonnegative,
            leafTerm_mul_eq_leafScalarDeficit d logPositive]
  -- The velocity tail lies below the floor of the first leaf.
  have tailBound : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        source.molecule.data.incidence p.epsilon) *
      ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
        (coveredWeightedPlusPayload p hd two f0 finite input 0) state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
        (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
        source.definition71Rho (goodCount input output.word leaf₀)
        (badCount output.word leaf₀) (unpaid leaf₀)) := by
    have reserveTail := tail_integral_le_reserve p hd two f0 finite input Cv beta 0 reserve
      reservePositive.le (by linarith)
      (schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    have crude := normalized_velocityTail_le_crude p hd two f0 finite input Cv beta betaPositive
      q ell before highest T horizon Bq BqNonnegative solutionBound schedule
    have floor := tail_le_floor (r := reserve) (Cv := Cv) (S := S)
      (c := max 1 (velocityTailLineConstant d beta Bq))
      (a := min 1 (C₀ * dyadicFactor d reserve * Delta)) (upsilon' := upsilon d) (d := d)
      (n := source.molecule.data.incidence.lineCount)
      (m := source.molecule.data.incidence.atomCount) reservePositive capRoom
      (le_max_left _ _) (lt_min one_pos CDeltaPositive) (min_le_left _ _) (upsilon_nonneg' d)
      (by omega) epsilonPositive tailSmall lines atoms
    have leafFloor := floor_le_leafScalar (d := d) (K := K₀ + 2 * (C954 : ℝ))
      (rho := source.definition71Rho) epsilonPositive epsilonOne logOne KNonnegative
      CDeltaPositive (leafExponent_le_upsilon_mul_atomCount hd output leaf₀)
    have deficitFloor := leafScalar_le_leafScalarDeficit (d := d)
      (K := K₀ + 2 * (C954 : ℝ)) (rho := source.definition71Rho)
      (m := source.molecule.data.incidence.atomCount) (good := goodCount input output.word leaf₀)
      (bad := badCount output.word leaf₀) (unpaid leaf₀) epsilonPositive epsilonOne
      CDeltaPositive.le
    have lineConstant : velocityTailLineConstant d beta Bq ^
        source.molecule.data.incidence.lineCount ≤
        (max 1 (velocityTailLineConstant d beta Bq)) ^ source.molecule.data.incidence.lineCount :=
      pow_le_pow_left₀ (velocityTailLineConstant_nonneg d beta BqNonnegative) (le_max_right _ _) _
    have inverseNonnegative : 0 ≤
        (p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg epsilonPositive.le _)
    calc _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            source.molecule.data.incidence p.epsilon) *
          (ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) := mul_le_mul_right reserveTail _
      _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              source.molecule.data.incidence p.epsilon) *
            ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
              (coveredWeightedPlusPayload p hd two f0 finite input beta) state
              ∂schedule.definition73ScheduledRegularJointMeasure input.presentations
                p.epsilon) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2)) *
          ENNReal.ofReal
            ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
              velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount) :=
          mul_le_mul_right crude _
      _ = ENNReal.ofReal (Real.exp (-reserve * (|Real.log p.epsilon| ^ Cv) ^ 2) *
          ((p.epsilon ^ ((d - 1) * source.molecule.data.incidence.lineCount))⁻¹ *
            velocityTailLineConstant d beta Bq ^ source.molecule.data.incidence.lineCount)) :=
          (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans ?_ ((floor.trans leafFloor).trans deficitFloor)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left lineConstant inverseNonnegative) (Real.exp_nonneg _)
  -- One more logarithm pays the tail.
  have doubling : ∀ leaf : Leaf output.word,
      2 * ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf) (unpaid leaf)) ≤
        ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
          (K₀ + 2 * (C954 : ℝ) + 1) Delta source.molecule.data.incidence.atomCount
          source.definition71Rho (goodCount input output.word leaf)
          (badCount output.word leaf) (unpaid leaf)) := by
    intro leaf
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (two_mul_leafScalarDeficit_le epsilonPositive logTwo rhoOne
      (by positivity))
  calc _ ≤ _ := plain
    _ ≤ _ := dyadic
    _ ≤ ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) +
          ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
            (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
            source.definition71Rho (goodCount input output.word leaf₀)
            (badCount output.word leaf₀) (unpaid leaf₀)) :=
        add_le_add (Finset.sum_le_sum fun leaf _ => perLeaf leaf) tailBound
    _ ≤ ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) +
          ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) :=
        add_le_add le_rfl (Finset.single_le_sum (f := fun leaf : Leaf output.word =>
          ENNReal.ofReal (leafScalarDeficit d p.epsilon (C₀ * dyadicFactor d reserve)
            (K₀ + 2 * (C954 : ℝ)) Delta source.molecule.data.incidence.atomCount
            source.definition71Rho (goodCount input output.word leaf)
            (badCount output.word leaf) (unpaid leaf))) (fun leaf _ => zero_le)
          (Finset.mem_univ leaf₀))
    _ = ∑ leaf : Leaf output.word, 2 * ENNReal.ofReal (leafScalarDeficit d p.epsilon
            (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ)) Delta
            source.molecule.data.incidence.atomCount source.definition71Rho
            (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun leaf _ => (two_mul _).symm
    _ ≤ _ := Finset.sum_le_sum fun leaf _ => doubling leaf

end Assembly

/-! ## The leaf sum of one source from the per-leaf sector bound with deficits -/

section SourceSum

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The (9.81) leaf sum with deficits of one source from the capped per-leaf bound**: the
deficit of `CappedLeafSumDeficitAt` at the schedule, with its two side conditions, and at a
threshold below the capped bound's, `e^{-max 1 (endDyadicConstant)}` and the tail threshold,
the normalized whole PLUS integral on the scheduled joint measure is at most the leaf sum of
the deficit scalars at `C = C₀ · dyadicFactor` and `K = K₀ + 2 C954 + 1`. -/
theorem normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt {d Gamma : ℕ} (hd : 2 ≤ d)
    {beta Bq C₀ : ℝ} {layers C954 : ℕ} {Cv K₀ : ℝ} {Delta : PositiveLayerWidth} {epsilonC : ℝ}
    (cappedAt : CappedLeafSumDeficitAt d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilonC)
    (reserve : ℝ) (betaPositive : 0 < beta) (reservePositive : 0 < reserve)
    (reserveUpper : reserve ≤ 1) (reserveRoom : 5 * reserve ≤ beta)
    (capRoom : ((velocityTailSizeExponent d layers : ℕ) : ℝ) + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (p : Proposition325Parameters) (dimensionEq : p.scaleDimension = d)
    (layersEq : p.L = layers) (GammaEq : p.Gamma = Gamma)
    (small : p.epsilon ≤ min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * (Delta.1 : ℝ))))))
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer))
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (rhoOne : 1 ≤ source.definition71Rho)
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (count954 : ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ∃ unpaid : Leaf output.word → ℕ,
      (∀ leaf : Leaf output.word, 2 * unpaid leaf ≤ goodCount input output.word leaf ∧
        2 * unpaid leaf ≤ source.definition71Rho) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
        (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) (Delta.1 : ℝ)
        source.molecule.data.incidence.atomCount source.definition71Rho
        (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallDyadic : p.epsilon ≤ Real.exp (-max 1 (endDyadicConstant d reserve).toReal) :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallTail := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (zero_le_one.trans (le_max_left _ _)) smallDyadic
  have GammaNonnegative : (0 : ℝ) ≤ p.Gamma := Nat.cast_nonneg _
  have logTwo : 2 ≤ |Real.log p.epsilon| := by linarith
  have smallGamma : p.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) := by
    apply le_exp_neg_of_le_abs_log epsilonPositive p.epsilon_lt_one
    rw [← GammaEq]
    exact logSmall
  have lines := lineCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  have atoms := atomCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  obtain ⟨unpaid, sides, capped⟩ := cappedAt p dimensionEq layersEq GammaEq smallC logSmall
    tauRange two f0 finite source constants input capLayer member tau_same density_same rhoOne
    output noTwo separated count954 q ell before highest T horizon solutionBound schedule
  exact ⟨unpaid, sides, normalized_originalPlus_le_leafScalarDeficit_sum_of_capped p hd two f0
    finite input tau_same density_same Cv beta reserve
    ((velocityTailSizeExponent d layers : ℕ) : ℝ) Bq C₀ K₀ (Delta.1 : ℝ) C954 betaPositive
    reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
    Delta.2 q ell before highest T horizon solutionBound logTwo dyadicSmall smallTail lines atoms
    rhoOne output (fun leaf => (count954 leaf).emptyEnd_le) schedule unpaid capped⟩

end SourceSum

/-! ## The per-candidate leaf sums with deficits -/

section CandidateHeads

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open MixedFixedRootComposition.Blocks

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- `RegularCandidateLeafSum` with deficits: for every genuine candidate of a nonempty root set
with its published membership and every Output of its candidate input with the lower no-weak
export, a per-leaf deficit with `2 · unpaid ≤ #good` and `2 · unpaid ≤ ρ`, and the candidate
integral is at most the leaf sum of the deficit scalars. -/
def RegularCandidateLeafSumDeficit (C K Delta : ℝ) : Prop :=
  ∀ (H : Finset ℕ), H.Nonempty → ∀ (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants)
      (output : Proposition97Qualified.Output outputConstants
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)),
      MixedFixedRootComposition.Blocks.LowerNoWeakExport output →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
              output.word leaf ∧
            2 * unpaid leaf ≤ (actualRegularImageCandidate cap target candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule (fullSourceImageRepresentative cap target).1)
            (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
            ((actualRegularImageCandidateInput cap hd two f0 finite convention target
              candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount
              (actualRegularImageCandidate cap target candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (actualRegularImageCandidateInput cap hd two f0 finite convention target
                  candidate)
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

/-- `LaterErrorCandidateLeafSumOn` with deficits. -/
def LaterErrorCandidateLeafSumDeficitOn (admissible : Constants → Prop) (C K Delta : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).toQualifiedSourceInput
              output.word leaf ∧
            2 * unpaid leaf ≤ (laterErrorImageCandidate hd later compatible rootCap target
              candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule
              (errorSourceImageRepresentative later hd compatible rootCap target).1)
            (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
              target)
            ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
              target candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (laterErrorImageCandidate hd later compatible rootCap target
                candidate).molecule.data.incidence.atomCount
              (laterErrorImageCandidate hd later compatible rootCap target
                candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (laterErrorImageCandidateInput hd two f0 finite convention later compatible
                  rootCap target candidate).toQualifiedSourceInput
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

/-- `FirstErrorCandidateLeafSumOn` with deficits. -/
def FirstErrorCandidateLeafSumDeficitOn (admissible : Constants → Prop) (C K Delta : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).toQualifiedSourceInput
              output.word leaf ∧
            2 * unpaid leaf ≤
              (firstErrorImageCandidate first rootCap target candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
            (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
              InitialLinkBoundaryConvention.near target)
            ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
              candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (firstErrorImageCandidate first rootCap target
                candidate).molecule.data.incidence.atomCount
              (firstErrorImageCandidate first rootCap target candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                  candidate).toQualifiedSourceInput
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

/-- The regular leaf sum without deficit is the case `unpaid = 0`. -/
theorem regularCandidateLeafSumDeficit_of_leafSum {C K Delta : ℝ}
    (h : RegularCandidateLeafSum hd two f0 finite ell convention C K Delta) :
    RegularCandidateLeafSumDeficit hd two f0 finite ell convention C K Delta := by
  intro H nonempty cap target candidate member outputConstants output exported
  refine ⟨fun _ => 0, fun _ => ⟨by simp, by simp⟩, ?_⟩
  simpa only [leafScalarDeficit_zero] using
    h H nonempty cap target candidate member outputConstants output exported

/-- The later-error leaf sum without deficit is the case `unpaid = 0`. -/
theorem laterErrorCandidateLeafSumDeficitOn_of_on {admissible : Constants → Prop} {C K Delta : ℝ}
    (h : LaterErrorCandidateLeafSumOn hd two f0 finite ell convention admissible C K Delta) :
    LaterErrorCandidateLeafSumDeficitOn hd two f0 finite ell convention admissible C K Delta := by
  intro later compatible s positiveS rootCap target candidate member outputConstants allowed
    output exported
  refine ⟨fun _ => 0, fun _ => ⟨by simp, by simp⟩, ?_⟩
  simpa only [leafScalarDeficit_zero] using
    h later compatible s positiveS rootCap target candidate member outputConstants allowed
      output exported

/-- The first-error leaf sum without deficit is the case `unpaid = 0`. -/
theorem firstErrorCandidateLeafSumDeficitOn_of_on {admissible : Constants → Prop} {C K Delta : ℝ}
    (h : FirstErrorCandidateLeafSumOn hd two f0 finite ell admissible C K Delta) :
    FirstErrorCandidateLeafSumDeficitOn hd two f0 finite ell admissible C K Delta := by
  intro first s positiveS rootCap target candidate member outputConstants allowed output exported
  refine ⟨fun _ => 0, fun _ => ⟨by simp, by simp⟩, ?_⟩
  simpa only [leafScalarDeficit_zero] using
    h first s positiveS rootCap target candidate member outputConstants allowed output exported

end CandidateHeads

section Production

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open MixedFixedRootComposition.Blocks
open Section92ActualCoveredWordVelocityTailB Section92ActualCoveredWordFullAssemblyB

/-- **The per-candidate leaf sums with deficits from the per-leaf sector bound with deficits and
the (9.54) counts** (the proof of `candidateLeafSums_of_capped`, the constants and thresholds
unchanged): for the datum `T β A B0` the reserve `min 1 (β/5)`, the sector constant `C₀` and
`C = C₀ · dyadicFactor`; for the layer count and a (9.54) constant with its counts, the cap
`Cv = max 1 ((S + 2)/2)`, the sector exponent `K₀` and `K = K₀ + 2 C954 + 1`; for the payment
width, the minimum of the sector, dyadic and tail thresholds. At every actual candidate of a
nonempty root set of the three families, the deficit of the sector input at the original
schedule, with its two side conditions, gives the deficit leaf sum
(`normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt`). -/
theorem candidateLeafSumsDeficit_of_capped (d Gamma : ℕ) (hd : 2 ≤ d)
    (sector : CappedLeafSumDeficitInput d Gamma hd) :
    ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ (C954 : ℕ) (admissible : Constants → Prop),
        Eq954RegularInput d C954 → Eq954ErrorInputOn d admissible C954 →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ Delta : ℝ, 0 < Delta → Delta < 1 →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          ∀ (parameters : Proposition325Parameters),
            parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
            parameters.epsilon ≤ epsilon0 →
            (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
            (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
            ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
              (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
              (q : TimeDependentDensity d),
              (∀ t ∈ paperSolutionTimeInterval T,
                BolNormBounded beta (q t)
                  (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                    d).toReal) →
              ∀ (convention : InitialLinkBoundaryConvention)
                (ell : PositiveCumulantLayerIndex parameters.L),
                ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                RegularCandidateLeafSumDeficit hd two f0 finite ell convention C K Delta ∧
                  LaterErrorCandidateLeafSumDeficitOn hd two f0 finite ell convention admissible
                    C K Delta ∧
                  FirstErrorCandidateLeafSumDeficitOn hd two f0 finite ell admissible C K
                    Delta := by
  intro T beta A B0 _nonnegativeT betaPositive _nonnegativeA _nonnegativeB0
  set Bq := (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal
    with BqDef
  have BqNonnegative : 0 ≤ Bq := ENNReal.toReal_nonneg
  set reserve := min 1 (beta / 5) with reserveDef
  have reservePositive : 0 < reserve := lt_min one_pos (by positivity)
  have reserveUpper : reserve ≤ 1 := min_le_left _ _
  have reserveRoom : 5 * reserve ≤ beta := by
    have := min_le_right 1 (beta / 5)
    linarith
  obtain ⟨C₀, C₀Positive, perLayers⟩ := sector beta Bq betaPositive BqNonnegative
  refine ⟨C₀ * dyadicFactor d reserve,
    mul_pos C₀Positive (lt_of_lt_of_le one_pos (one_le_dyadicFactor d reserve)), ?_⟩
  intro L _positiveL C954 admissible regular954 error954
  set Cv := max 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2) with CvDef
  have CvOne : 1 ≤ Cv := le_max_left _ _
  have capRoom : ((velocityTailSizeExponent d L : ℕ) : ℝ) + 2 ≤ 2 * Cv := by
    have := le_max_right 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2)
    linarith
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers L C954 Cv CvOne
  have C954Nonnegative : (0 : ℝ) ≤ C954 := Nat.cast_nonneg C954
  refine ⟨K₀ + 2 * (C954 : ℝ) + 1, by linarith, ?_⟩
  intro Delta DeltaPositive DeltaSmall
  let width : PositiveLayerWidth := ⟨⟨Delta, DeltaPositive.le⟩, NNReal.coe_pos.mp DeltaPositive⟩
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth width DeltaSmall
  refine ⟨min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * Delta)))),
    lt_min positiveC (lt_min (Real.exp_pos _) (tailThreshold_pos _ _ _ _)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    standing convention ell coveredBefore
  have widthLe : parameters.tau.1 ≤ width.1 := NNReal.coe_le_coe.mp widthBound
  have horizon : (parameters.L : ℝ) * (parameters.tau.1 : ℝ) ≤ T := by
    simpa only [BlueprintNativeLayerRecursion.nativeGridTime, NNReal.coe_mul,
      NNReal.coe_natCast] using gridBound
  have solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq := standing
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member outputConstants output exported
    have noTwo : (actualRegularImageCandidate cap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.2.noTwoOvSegments
    have rhoOne : 1 ≤ (actualRegularImageCandidate cap target candidate).definition71Rho := by
      apply Section92ActualLeafCountsB.one_le_definition71Rho_of_rootCard_pos
      rw [actualRegularImageCandidate_rootCard cap target candidate]
      exact nonempty.card_pos
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo (lowerNoWeakExport_core output exported)
    have highest : (actualRegularImageCandidate cap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ := normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (actualRegularImageCandidate cap target candidate) outputConstants
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) ell
      (Section92ActualLeafCountsB.member_of_regularQualifiedMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (regular954 parameters ell _ member _ outputConstants output exported) q ell.1
      coveredBefore highest T horizon solutionBound
      (originalSchedule (fullSourceImageRepresentative cap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound
  · intro later compatible' s positiveS rootCap target candidate member outputConstants
      admissibleConstants output exported
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have highest : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ := normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      outputConstants
      (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
        target candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (errorSourceImageRepresentative later hd compatible' rootCap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound
  · intro first s positiveS rootCap target candidate member outputConstants admissibleConstants
      output exported
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (firstErrorImageCandidate first rootCap target candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have highest : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ := normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (firstErrorImageCandidate first rootCap target candidate)
      outputConstants
      (firstErrorImageCandidateInput hd two f0 finite first rootCap target
        candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound

end Production

/-! ## The leaf-sum producer with deficits, its consumer and Theorem 1 -/

section Producers

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open Section92DiscreteInterpolation Section92WholeRateNumericAbsorption

/-- **The per-candidate leaf-sum producer with deficits and with the error-family Outputs of
bounded `C*`**: `UniformActualCandidateLeafSumProducerBounded` (same quantifiers, same order)
with the three deficit heads in place of the leaf sums. -/
def UniformActualCandidateLeafSumProducerBoundedDeficit (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ cStarBound : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ Delta : ℝ, 0 < Delta → Delta < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon ≤ epsilon0 →
          (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
          (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
            (q : TimeDependentDensity d),
            Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
            FiniteIntervalClassicalBoltzmannSolution T f0 q →
            Boltzmann.Main.maxwellianEssSupBound beta A q T →
            (∀ t ∈ paperSolutionTimeInterval T,
              BolNormBounded beta (q t)
                (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                  d).toReal) →
            ∀ (convention : InitialLinkBoundaryConvention)
              (ell : PositiveCumulantLayerIndex parameters.L),
              ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
              RegularCandidateLeafSumDeficit hd two f0 finite ell convention C K Delta ∧
                LaterErrorCandidateLeafSumDeficitOn hd two f0 finite ell convention
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta ∧
                FirstErrorCandidateLeafSumDeficitOn hd two f0 finite ell
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta

/-- **The named inputs of the Section 9.2 per-leaf chain with deficits**: the per-leaf sector
bound in the capped (9.81) form with unpaid good empty ends (`CappedLeafSumDeficitInput`), and
the (9.54) counts of `NinePointTwoPerLeafInputsBounded` (the error-family constant depending on a
bound of `C*`). -/
structure NinePointTwoPerLeafInputsBoundedDeficit (d Gamma : ℕ) (hd : 2 ≤ d) : Prop where
  sector : CappedLeafSumDeficitInput d Gamma hd
  eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954
  eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
    Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954

/-- The bounded named inputs without deficit are deficit inputs with `unpaid = 0`. -/
theorem ninePointTwoPerLeafInputsBoundedDeficit_of_bounded {d Gamma : ℕ} {hd : 2 ≤ d}
    (inputs : NinePointTwoPerLeafInputsBounded d Gamma hd) :
    NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd :=
  ⟨cappedLeafSumDeficitInput_of_cappedLeafSumInput d Gamma hd inputs.sector, inputs.eq954Regular,
    inputs.eq954Error⟩

/-- The bounded producer without deficit is a deficit producer with `unpaid = 0`. -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficit_of_bounded (d Gamma : ℕ)
    (hd : 2 ≤ d) (bounded : UniformActualCandidateLeafSumProducerBounded d Gamma hd) :
    UniformActualCandidateLeafSumProducerBoundedDeficit d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    bounded T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL cStarBound => ?_⟩
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL cStarBound
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  obtain ⟨regular, later, first⟩ := sums parameters compatible sameL sameGamma small logSmall
    widthBound gridBound two f0 finite q regularity solution maxwellian standing convention ell
    coveredBefore
  exact ⟨regularCandidateLeafSumDeficit_of_leafSum hd two f0 finite ell convention regular,
    laterErrorCandidateLeafSumDeficitOn_of_on hd two f0 finite ell convention later,
    firstErrorCandidateLeafSumDeficitOn_of_on hd two f0 finite ell first⟩

/-- **The bounded per-candidate leaf-sum producer with deficits from the named inputs with
deficits** (the proof of `uniformActualCandidateLeafSumProducerBounded_of_inputs`). -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficit_of_inputs (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd) :
    UniformActualCandidateLeafSumProducerBoundedDeficit d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C954r, regular954⟩ := inputs.eq954Regular
  obtain ⟨C, positiveC, perL⟩ := candidateLeafSumsDeficit_of_capped d Gamma hd inputs.sector
    T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL cStarBound => ?_⟩
  obtain ⟨C954e, error954⟩ := inputs.eq954Error cStarBound
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL (max C954r C954e)
    (fun constants => constants.cStar ≤ cStarBound)
    (regular954.mono (le_max_left _ _)) (error954.mono (le_max_right _ _))
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    _regularity _solution _maxwellian standing convention ell coveredBefore
  exact sums parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0
    finite q standing convention ell coveredBefore

/-- **The leaf-sum producer with deficits yields the scaled rooted per-candidate rates at the
positive root sets**, the head `UniformActualImageCandidateRateProducerScaledPositive` of the
route without deficit. The proof of
`uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBounded` with the deficit
scalar payment: given the datum, `C' = 2^36 · C`; given the layer count, the Proposition 9.7
export constants, the producer's `K` at `cStarBound = C*`, `D = ⌈C*⌉` and the class-rate family
`leafSumClassRates C (2K) C* C13 D` (logarithmic exponent `2K + C*`); given the payment width,
the minimum of the leaf-sum threshold, the deficit absorption threshold
(`exists_numericAbsorptionDeficit`, depending on `K` only) and half the export threshold. Each
candidate's deficit, with `2 · unpaid ≤ #good` and `2 · unpaid ≤ ρ`, is paid by
`rooted_le_of_regularOutput_deficit` / `rooted_le_of_normalizedErrorOutput_deficit`. -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficit
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (leafSum : UniformActualCandidateLeafSumProducerBoundedDeficit d Gamma hd) :
    UniformActualImageCandidateRateProducerScaledPositive d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    leafSum T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨68719476736 * C, mul_pos (by norm_num) positiveC, ?_⟩
  intro L positiveL
  obtain ⟨outputConstants, caseBase, epsilonExport, exportPositive, _exportSmall,
    regularExport, errorExport⟩ :=
    Proposition97Qualified.c12_prop97_export d L Gamma hd positiveL
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL outputConstants.cStar
  obtain ⟨D, payment⟩ := exists_nat_ge outputConstants.cStar
  have cStarNonnegative : 0 ≤ outputConstants.cStar :=
    zero_le_one.trans outputConstants.cStar_one
  have doubleNonnegative : 0 ≤ 2 * K := by linarith
  refine ⟨leafSumClassRates C (2 * K) outputConstants.cStar outputConstants.cThirteen D positiveC
    doubleNonnegative cStarNonnegative outputConstants.cThirteen_pos, rfl, ?_⟩
  intro Delta deltaPositive deltaSmall
  obtain ⟨epsilonLeaf, leafPositive, leafRates⟩ := perWidth Delta deltaPositive deltaSmall
  obtain ⟨epsilonNumeric, numericPositive, _numericSmall, absorb⟩ :=
    exists_numericAbsorptionDeficit d K nonnegativeK
  refine ⟨min epsilonLeaf (min epsilonNumeric (epsilonExport / 2)),
    lt_min leafPositive (lt_min numericPositive (half_pos exportPositive)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  have smallLeaf : parameters.epsilon ≤ epsilonLeaf := small.trans (min_le_left _ _)
  have smallNumeric : parameters.epsilon ≤ epsilonNumeric :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallExport : parameters.epsilon < epsilonExport :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self exportPositive)
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have sameC : (leafSumClassRates C (2 * K) outputConstants.cStar outputConstants.cThirteen D
      positiveC doubleNonnegative cStarNonnegative outputConstants.cThirteen_pos).C =
        outputConstants.caseBase * C := by
    show (68719476736 : ℝ) * C = outputConstants.caseBase * C
    rw [caseBase]
  have deltaSmallOne : Delta ≤ 1 := deltaSmall.le
  obtain ⟨regularLeaf, laterLeaf, firstLeaf⟩ :=
    leafRates parameters compatible sameL sameGamma smallLeaf logSmall widthBound gridBound two
      f0 finite q regularity solution maxwellian standing convention ell coveredBefore
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member
    obtain ⟨output, exported⟩ :=
      regularExport parameters compatible sameL sameGamma smallExport ell
        (actualRegularImageCandidate cap target candidate) member
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
        (actualRegularImageCandidateInput_aligned cap hd two f0 finite convention target
          candidate)
    have rootEq := actualRegularImageCandidate_rootCard cap target candidate
    have profileEq := actualRegularImageCandidate_profile cap target candidate
    have atomEq :
        (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount =
        (regularImageProfile cap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (actualRegularImageCandidate cap target candidate).definition71Rho =
        (regularImageProfile cap target).2 := congrArg Prod.snd profileEq
    have rhoPositive : 0 < (actualRegularImageCandidate cap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho (actualRegularImageCandidate cap target candidate)
      rw [rootEq] at bound
      exact lt_of_lt_of_le nonempty.card_pos bound
    obtain ⟨unpaid, sides, leafBound⟩ := regularLeaf H nonempty cap target candidate member
      outputConstants.toConstants output exported
    have paid := rooted_le_of_regularOutput_deficit hd output absorb _ sameC rfl rfl
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro later compatible' s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (laterErrorImageCandidate hd later compatible' rootCap target candidate) member
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
          target candidate) rfl
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (laterErrorImageCandidate hd later compatible' rootCap target candidate) s roots
    have atomEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.atomCount =
          (errorImageProfile later hd compatible' rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho = (errorImageProfile later hd compatible' rootCap target).2 :=
      congrArg Prod.snd profileEq
    have rhoPositive : 0 < (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      rw [rootEq] at bound
      omega
    obtain ⟨unpaid, sides, leafBound⟩ := laterLeaf later compatible' s positiveS rootCap target
      candidate member outputConstants.toConstants le_rfl output exported
    have paid := rooted_le_of_normalizedErrorOutput_deficit hd output absorb _ D sameC rfl rfl rfl
      payment parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro first s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (firstErrorImageCandidate first rootCap target candidate) member
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate) rfl
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (firstErrorImageCandidate first rootCap target candidate) s roots
    have atomEq : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.atomCount =
          (firstErrorAttainedProfile first rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (firstErrorImageCandidate first rootCap target candidate).definition71Rho =
        (firstErrorAttainedProfile first rootCap target).2 := congrArg Prod.snd profileEq
    have rhoPositive :
        0 < (firstErrorImageCandidate first rootCap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (firstErrorImageCandidate first rootCap target candidate)
      rw [rootEq] at bound
      omega
    obtain ⟨unpaid, sides, leafBound⟩ := firstLeaf first s positiveS rootCap target candidate
      member outputConstants.toConstants le_rfl output exported
    have paid := rooted_le_of_normalizedErrorOutput_deficit hd output absorb _ D sameC rfl rfl rfl
      payment parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid

/-- **Theorem 1 from the bounded per-candidate leaf-sum producer with deficits and the two other
named producers.** -/
theorem theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (leafSum : UniformActualCandidateLeafSumProducerBoundedDeficit d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers d Gamma hd positiveGamma
    (uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficit d Gamma hd
      leafSum)
    coveredThrough proposition63

/-- **Theorem 1 from the named Section 9.2 per-leaf inputs with deficits** (the per-leaf sector
bound with unpaid good empty ends, `CappedLeafSumDeficitInput`; the (9.54) counts, the
error-family constant depending on a bound of `C*`) and the two other named producers: the named
producers of `theoremOneClassicalExplicitRateStatement_of_ninePointTwoInputs`, with the sector
input `CappedLeafSumDeficitInput` in place of `CappedLeafSumInput`. -/
theorem theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputs
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (inputs : NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducers d Gamma hd
    positiveGamma (uniformActualCandidateLeafSumProducerBoundedDeficit_of_inputs d Gamma hd inputs)
    coveredThrough proposition63

end Producers

end

end Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly
