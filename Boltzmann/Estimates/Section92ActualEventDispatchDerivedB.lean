module

public import Boltzmann.Estimates.Section92ActualThirtyThreeATransferB
public import Boltzmann.Estimates.Section92ActualGoodFourTransferB

/-!
# The per-leaf event cost of the extended fold, with the derived transfers

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78) (printed pp. 88–89), Propositions 9.1–9.3 (pp. 75–83), Definition 9.4
and Remark 9.5 (p. 76, pp. 83–84).

`eventCostB_fold_dispatchB` of `Section92ActualEventDispatchB` takes four
named transfers. Three of them are now derived up to the initial-link
branches of Definition 9.4:

* `ThirtyThreeATransfersB` (the `{3}` node of a good `{33A}`):
  `thirtyThreeATransfersB_derived`, under `ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)`;
* `GoodThreeTransfersB`: `goodThreeTransfersB_of_linkTransfersB` from
  `GoodThreeLinkTransfersB` (the good `{3}` blocks good only through an
  initial link);
* `GoodFourTransfersB`: `goodFourTransfersB_of_linkTransfersB` from
  `GoodFourLinkTransfersB` (the good unmarked `{4}` blocks good only through
  an initial link), under `ε ≤ exp (-goodFourThreshold d τ)`.

`eventCostB_fold_dispatch_derivedB` restates the dispatch with the named
inputs `GoodThreeLinkTransfersB`, `GoodFourLinkTransfersB` and
`FortyFourTransfersB` only.

Nonclaims: the initial-link branches and the `{44}` transfer stay named
inputs (the `{44}` shape certificate needs the regularity after fixing of
both free ends, which Definition 9.4(3d) does not give; see the report of
this module's author); no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEventDispatchDerivedB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualEventFoldB Section92ActualEventSectorB Section92ActualEventTransfersB
open Section92ActualIsolatedEventTransfersB Section92ActualIsolatedGoodEventMass
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualThirtyThreeBNodeMassB Section92ThirtyThreeBLeafKernelMass
open Section92ActualEventDispatchB Section92ActualGoodThreeExternalTransferB
open Section92ActualGoodFourTransferB Section92ActualThirtyThreeATransferB
open Section92ActualPrefixClockSupportB
open Section92ActualThirtyThreeATubeVolume (tubeThreshold)
open scoped ENNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The event cost of a leaf at the fold parameter, with the derived
transfers.** As `eventCostB_fold_dispatchB`, with the named inputs
`ThirtyThreeATransfersB`, `GoodThreeTransfersB`, `GoodFourTransfersB`
replaced by their derivations: the remaining named inputs are the
initial-link transfers of good `{3}` and good `{4}` blocks and the `{44}`
transfer; the two new conditions on `ε` are the thresholds of the `{33A}`
tube estimate and of the good `{4}` event mass. -/
theorem eventCostB_fold_dispatch_derivedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (gamma0 : ℝ) (gamma0Positive : 0 < gamma0) (Cv Cx : ℝ) (CvNonneg : 0 ≤ Cv)
    (logOne : 1 ≤ |Real.log p.epsilon|) (smallQuarter : p.epsilon ≤ 1 / 4)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau)
    (smallNonserial : p.epsilon ≤ MixedFixedRootComposition.ThirtyThreeB.nonserialThreshold d)
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (smallGoodFour : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (goodThreeLinks : GoodThreeLinkTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv)
    (goodFourLinks : GoodFourLinkTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (fortyFour : FortyFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx) :
    let gamma := gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))
    let M := p.epsilon ^ RawIncidence.upsilon d *
      |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv
    let cost := eventCostB p output leaf select noTwo gamma Cv M Cx
    let c₁ := eventLossConstantB d gamma0 (input.tau.1 : ℝ)
    let K₁ := eventLossExponentB d Cv Cx
    1 ≤ c₁ ∧ 0 ≤ K₁ ∧ (∀ j, cost j ≠ ⊤) ∧
    (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more (cost n)) ∧
    (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf select n → cost n ≤ 1) ∧
    (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf select n →
        ENNReal.ofReal (prefixGainWeightB output leaf select n) * cost n ≤
          ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
            ENNReal.ofReal (prefixBlockFactorB output leaf select n)) := by
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have gammaPositive : 0 < gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)) :=
    mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)
  exact eventCostB_fold_dispatchB p hd two f0 finite output leaf select noTwo tau_same beta
    betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound gamma0
    gamma0Positive Cv Cx CvNonneg logOne smallQuarter separated smallLeaf smallNonserial smallFour
    radiusBound
    (thirtyThreeATransfersB_derived p hd two f0 finite output leaf select noTwo tau_same beta
      betaPositive _ gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound
      Cv smallTube)
    (goodThreeTransfersB_of_linkTransfersB p hd two f0 finite output leaf select noTwo tau_same
      beta betaPositive _ gammaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound Cv CvNonneg smallQuarter goodThreeLinks)
    (goodFourTransfersB_of_linkTransfersB p hd two f0 finite output leaf select noTwo tau_same
      beta betaPositive _ gammaPositive.le q ell before highest T horizon Bq BqNonnegative
      solutionBound Cv Cx smallGoodFour radiusBound goodFourLinks)
    fortyFour

end

end Boltzmann.Estimates.Section92ActualEventDispatchDerivedB
