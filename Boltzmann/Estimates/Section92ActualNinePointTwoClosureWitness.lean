module

public import Boltzmann.Estimates.Section92ActualLinkLedgerWitnessB
public import Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B

/-!
# The capped (9.81) leaf sum with the canonical deficit on admissible Outputs

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral and the
fold (9.72)–(9.80), the per-leaf (9.81) and the paragraph after it (printed
pp. 88–90), the (9.54) counts (pp. 85–86), Definition 9.4(3f) (p. 84), the
initial-link factor (3.9) (p. 33) and Definition 7.1 (p. 62).

The deficit ledger input at incoming-witness choices restricted to the Output
cores satisfying a per-output predicate `Admissible`
(`Section92ActualLinkLedgerWitnessB.LedgerDeficitWitnessTransfersInputWS`) feeds
the per-leaf (9.81) bound of `Section92ActualLinkWitnessDeficit2B` on exactly
those cores. This module copies the bridge
`Section92ActualLinkWitnessDeficit2B.cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW`
with that restriction, and keeps the deficit of a leaf explicit: it is the number
of its canonical unpaid empty ends `canonicalUnpaidB`.

## What is proved

* `CappedLeafSumCanonicalAtS`, `CappedLeafSumCanonicalInputS`: the quantifiers,
  order and constants of `CappedLeafSumDeficitAt` / `CappedLeafSumDeficitInput`
  (`Section92ActualNinePointTwoDeficitAssembly`), with the extra premise
  `Admissible output` right after `ThirtyThreeBSeparatedOnRestrictionCore output`,
  and with the per-leaf deficit fixed to `#canonicalUnpaidB output leaf` (its two
  side conditions are `canonicalUnpaid_bounds_of_member`, not restated).
* `cappedLeafSumCanonicalInputS_of_ledgerDeficitWitnessTransfersWS`: the
  restricted witness input gives `CappedLeafSumCanonicalInputS` (same constants as
  the unrestricted bridge: `C₀ = nineEightyOneConstant d Γ (min 1 (β/40)) Bq`,
  `K₀ = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`).

## Nonclaims

The restricted witness input is not produced here, and nothing is claimed for
Outputs that are not admissible.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoClosure

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open Section92ActualLinkEmptyMatchingB Section92ActualLinkWitnessDeficitB
open Section92ActualLinkLedgerWitnessB Section92ActualLinkWitnessDeficit2B
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualWordComponentFactorB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

/-! ## The capped (9.81) leaf sum with the canonical deficit on admissible Outputs -/

section Canonical

/-- **The capped (9.81) leaf bound with the canonical deficit on admissible
Outputs, at fixed constants and threshold.** Exactly `CappedLeafSumDeficitAt`
(same quantifiers, same order, same constants) with the extra premise
`Admissible output` right after `ThirtyThreeBSeparatedOnRestrictionCore output`,
and with the deficit of a leaf the number of its canonical unpaid empty ends
`#canonicalUnpaidB output leaf` (fixed, not existential). -/
def CappedLeafSumCanonicalAtS (d Gamma : ℕ) (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
    (beta Bq C₀ : ℝ) (layers C954 : ℕ) (Cv K₀ : ℝ) (Delta : PositiveLayerWidth)
    (epsilon0 : ℝ) : Prop :=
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
    ThirtyThreeBSeparatedOnRestrictionCore output → Admissible output →
    (∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf) →
  ∀ (q : TimeDependentDensity d) (ell : ℕ)
    (_before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
    (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
    (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
  ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal
      (|Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
            ((canonicalUnpaidB output leaf).card : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
        ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)

/-- **The capped (9.81) leaf sum with the canonical deficit on admissible
Outputs**: the quantifiers and constants of `CappedLeafSumDeficitInput`, with
`CappedLeafSumCanonicalAtS` at the end. -/
def CappedLeafSumCanonicalInputS (d Gamma : ℕ) (hd : 2 ≤ d)
    (Admissible : OutputAdmissibleB d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumCanonicalAtS d Gamma hd Admissible beta Bq C₀ layers C954 Cv K₀ Delta
            epsilon0

/-- **The capped (9.81) leaf sum with the canonical deficit on admissible
Outputs, from the deficit ledger input at incoming-witness choices restricted to
them**: the proof of
`Section92ActualLinkWitnessDeficit2B.cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW`,
the restricted input being applied at the admissible Output; the per-leaf bound
`exists_actual_word_981_capped_per_leaf_ledger_canonicalW` gives the leaf sum
with the canonical deficit directly. -/
theorem cappedLeafSumCanonicalInputS_of_ledgerDeficitWitnessTransfersWS (d Gamma : ℕ)
    (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
    (transfers : LedgerDeficitWitnessTransfersInputWS d Gamma hd Admissible) :
    CappedLeafSumCanonicalInputS d Gamma hd Admissible := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d Gamma gamma Bq,
    nineEightyOneConstant_pos d Gamma gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv (2 * K₁),
    nineEightyOneLogExponent_nonneg d layers C954 (by linarith), ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ :=
    exists_actual_word_981_capped_per_leaf_ledger_canonicalW layers Gamma Delta Cv beta gamma hd
      betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-(c₁ ^ 2))) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated admissible count954
    q ell before highest T horizon solutionBound schedule X one
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-(c₁ ^ 2)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ^ 2 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by positivity) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, links, ledger, cost, t, canonical, transfer, terminal,
    unitNodes, lossNodes, terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT
      logSmall tauRange two f0 finite source constants input capLayer member tau_same density_same
      rhoOne output noTwo separated admissible q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  obtain ⟨_sides, bound⟩ := perOutput output noTwo separated tau_same tauRange q ell before highest
    T horizon Bq BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁
    K₁Nonnegative logLarge BqLog links ledger cost t canonical transfer terminal unitNodes
    lossNodes terminalBound count954 (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf)
  exact bound schedule X one

end Canonical

end

end Boltzmann.Estimates.Section92ActualNinePointTwoClosure
