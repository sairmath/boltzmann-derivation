module

public import Boltzmann.Estimates.Section92TruncationMemberPerLeaf
public import Boltzmann.Estimates.Section92ActualNinePointTwoClosure

/-!
# The per-leaf (9.81) sector input for every source with the facts, and for `F^trc.err`

Locked arXiv:2408.07818v3: the per-leaf (9.81) and the paragraph after it, Part 6
(printed pp. 88–90), the (9.54) counts (pp. 85–86), Proposition 9.8 (pp. 90–94),
Definition 3.20(4) with (3.7) (p. 32), and the remark of Section 15 that the Section
9.2 analysis applies to `F^trc.err` "with slightly worse constants".

The per-leaf (9.81) engine of Section 9.2,
`Section92ActualNinePointTwoClosure.ninePointTwoPerLeafInputsBoundedDeficitNB_holds`,
is stated for sources in `F` or in bounded `F^err`. Its chain reads the membership only
through the facts `PerLeafSourceFacts` (`Section92TruncationMemberFacts`), which the
truncation-error representatives also have (with the wide envelope: cluster cap
`3 Λ + 1`, recollision cap `2 Γ`). This module copies the top of the chain (the
ledger input at incoming-witness choices, the canonical-deficit leaf sum, the cell
symmetrization) with the membership replaced by the facts, on top of the copies in
`Section92TruncationMemberOuter` and `Section92TruncationMemberPerLeaf`. All
published statements are unchanged; every name here ends in `F` (or `On`).

The existential constants of the sector input are those of the published chain at
`2 Γ`: `C₀ = nineEightyOneConstant d (2 Γ) (min 1 (β/40)) Bq`; the log exponent and
the quantifier order are unchanged.

## What is proved

* `LedgerDeficitWitnessTransfersInputWSF`, `LedgerRouteNamedInputsBWF`,
  `ledgerDeficitWitnessTransfersInputWSF_of_matchedEmptyBWF`,
  `ledgerRouteNamedInputsBWF_of_target`, `ledgerDeficitWitnessTransfersInputWSF_of_target`;
  `CappedLeafSumCanonicalAtSF`, `CappedLeafSumCanonicalInputSF`,
  `cappedLeafSumCanonicalInputSF_of_ledgerDeficitWitnessTransfersWSF`;
  `CappedLeafSumDeficitAtNBF`, `CappedLeafSumDeficitInputNBF`,
  `cappedLeafSumDeficitInputNBF_of_ledgerDeficitWitnessTransfersWSF`: the copies.
* `cappedLeafSumDeficitInputNBF_holds`: **the per-leaf (9.81) sector input holds for every
  source with the facts** (the analogue of `ninePointTwoPerLeafInputsBoundedDeficitNB_holds`,
  through the proved terminal theorem `matchedEmptyTerminalWTarget`), and
  `ninePointTwoPerLeafInputsBoundedDeficitNBF_holds` (with the proved (9.54) counts).
* `CappedLeafSumDeficitAtNBOn`, `CappedLeafSumDeficitInputNBOn`: the sector input for an
  arbitrary source predicate; `cappedLeafSumDeficitInputNBOn_of_facts` and
  `cappedLeafSumDeficitInputNBOn_holds`: it holds for every source predicate that yields
  the facts (given the standing `2 ≤ Λ_k`).
* `cappedLeafSumDeficitInputNBTruncation_holds`: the sector input for the truncation-error
  sources `ExactIsFTruncationErrorRepresentative (p.fParameters capLayer)`;
  `cappedLeafSumDeficitInputNBThreeFamilies_holds`: for `F ∨ bounded F^err ∨ F^trc.err`.
* `cappedLeafSumDeficitInputNB_of_NBF`, `cappedLeafSumDeficitInputNB_holds_of_facts`: the
  faithfulness bridge back to the published `CappedLeafSumDeficitInputNB`.

## Nonclaims

The other premises of the per-leaf engine (`QualifiedSourceInput source .regular`, which
needs `IsFull`; `1 ≤ source.definition71Rho`; the `PerLeafCore` Output with the {33B}
separation, no O-born empty end and the (9.54) counts) are unchanged and are not
produced here for truncation sources.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92TruncationMemberInputs

open private exists_log_good_payment
  from Boltzmann.Estimates.Section92ActualNinePointTwoClosureSymmetrized

noncomputable section

/-! ## The ledger input at incoming-witness choices on the source facts -/

section Ledger

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB nonserialThreshold nonserialThreshold_pos)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualPrefixBlockReaderB Section92ActualEventDispatchB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualTerminalFourCertificateB
open Section92ActualPrefixPortIdentificationB Section92ActualGoodFourTransferB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualThirtyThreeBNodeMassB Section92ThirtyThreeBLeafKernelMass
open Section92ActualThirtyThreeATubeVolume Section92ActualPrefixClockSupportB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open Section92ActualLinkUniformInputsB Section92ActualLinkTerminalReadingB
open Section92ActualLinkTerminalFourB Section92ActualLinkReadOnceB Section92ActualLinkInputsB
open Section92ActualLinkEmptyLedgerB Section92ActualLinkEmptyMatchingB
open Section92ActualLinkActualLedgerB Section92ActualLinkDeficitInputB
open Section92ActualFortyFourRegularityFreeTransfersB Section92ActualFortyFourTransfersDerivedB
open Section92ActualLinkWeightedSectorB Section92ActualNinePointTwoAssembly
open Section92ActualLinkLedgerTransfersB Section92ActualMatchedEmptyTerminalStatementB
open Section92ActualLinkWitnessDeficitB Section92ActualOBornEmptyEnds
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators
open Section92ActualLinkLedgerWitnessB Section92TruncationMemberFacts

/-- (Copy of
`Section92ActualLinkLedgerWitnessB.LedgerDeficitWitnessTransfersInputWS`
on `PerLeafSourceFacts`.)
**The deficit ledger input at incoming-witness choices, for admissible
outputs**: `LedgerDeficitWitnessTransfersInputW` with every output core required
to satisfy `Admissible` (alongside `ThirtyThreeBSeparatedOnRestrictionCore`);
everything else is identical. -/
def LedgerDeficitWitnessTransfersInputWSF (d Gamma : ℕ) (hd : 2 ≤ d)
    (Admissible : OutputAdmissibleB d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq → ∀ (layers : ℕ) (Cv : ℝ), 1 ≤ Cv →
    ∃ c₁ K₁ : ℝ, 1 ≤ c₁ ∧ 0 ≤ K₁ ∧
      ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
          p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
          (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
        ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (source : InitialGainMolecule) (constants : Constants)
          (input : QualifiedSourceInput source .regular d p.epsilon)
          (capLayer : PositiveCumulantLayerIndex p.L),
          PerLeafSourceFacts (p.fParameters capLayer) source →
          input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
          1 ≤ source.definition71Rho →
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output → Admissible output →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
          (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ gammaFold : ℝ, gammaFold ≤ beta / 10 ∧
        ∃ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ leaf : Leaf output.word, (ledger leaf).unpaid = canonicalUnpaidB output leaf) ∧
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d)
              (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p hd two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) ∧
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p hd two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) ∧
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) ∧
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n *
                      (c₁ * |Real.log p.epsilon| ^ K₁ * p.epsilon ^ upsilon d) ^
                        (ledger leaf).count n)) ∧
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  (ledger leaf).relievedFactor e))

/-- (Copy of
`Section92ActualLinkLedgerWitnessB.LedgerRouteNamedInputsBW`
on `PerLeafSourceFacts`.)
**The named inputs of the ledger route at witness choices, for admissible
outputs**: the binders of `LedgerRouteNamedInputsB` with every output core
admissible; every leaf carries `LedgerRouteLeafInputsBW`. -/
def LedgerRouteNamedInputsBWF (d Gamma : ℕ) (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d) :
    Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq → ∀ (layers : ℕ) (Cv : ℝ), 1 ≤ Cv →
  ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
  ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
    ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
      p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
      (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
    ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
      (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
      (source : InitialGainMolecule) (constants : Constants)
      (input : QualifiedSourceInput source .regular d p.epsilon)
      (capLayer : PositiveCumulantLayerIndex p.L),
      PerLeafSourceFacts (p.fParameters capLayer) source →
      input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
      1 ≤ source.definition71Rho →
    ∀ (output : PerLeafCore constants input)
      (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
      ThirtyThreeBSeparatedOnRestrictionCore output → Admissible output →
    ∀ (q : TimeDependentDensity d) (ell : ℕ)
      (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
      (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
      (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
      (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
      p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)) →
    ∀ leaf : Leaf output.word,
      LedgerRouteLeafInputsBW p hd two f0 finite output leaf noTwo beta Bq q ell before highest Cv

/-- (Copy of
`Section92ActualLinkLedgerWitnessB.ledgerDeficitWitnessTransfersInputWS_of_matchedEmptyBW`
on `PerLeafSourceFacts`.)
**The deficit ledger input at witness choices, for admissible outputs, from
the named inputs of the ledger route at witness choices.** As
`ledgerDeficitWeightedNodeTerminalTransfersInput_of_matchedEmptyB`, with the
terminal of `exists_weighted_terminal_ledger_transfer_and_boundBW`. The
fold parameter is `γ = (β/10) |log ε|^(-2 Cv)`, the position exponent
`Cx = originalPlusLogTubeExponent d L Cv`, the loss constants
`c₁ = max 2 (2 · eventLossConstantB d (β/10) 1)` and
`K₁ = max 0 (max eventLossExponentB terminalLogExponent)` (fixed before the
payment width); per leaf the ledger assignment `ledgerAssignmentB` (the node
weights of the canonical assignment), the actual ledger `actualLedgerB`
(nothing relocated, the canonical unpaid ends), the node cost
`linkEventCostB …` of the link-weighted dispatch (its node inputs derived,
`Section92ActualLinkUniformInputsB`) and the terminal cost of
`exists_weighted_terminal_ledger_transfer_and_boundBW`. -/
theorem ledgerDeficitWitnessTransfersInputWSF_of_matchedEmptyBWF (d Gamma : ℕ)
    (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
    (inputs : LedgerRouteNamedInputsBWF d Gamma hd Admissible) :
    LedgerDeficitWitnessTransfersInputWSF d Gamma hd Admissible := by
  intro beta Bq betaPositive BqNonnegative layers Cv CvOne
  have gamma0Positive : 0 < beta / 10 := by positivity
  have CvNonneg : (0 : ℝ) ≤ Cv := zero_le_one.trans CvOne
  set Cx := Section92ActualOriginalPlusLogTubeRadius.originalPlusLogTubeExponent d layers Cv
    with CxDef
  have CxNonneg : 0 ≤ Cx := by
    rw [CxDef]
    unfold Section92ActualOriginalPlusLogTubeRadius.originalPlusLogTubeExponent
    positivity
  set c₁ := max 2 (2 * eventLossConstantB d (beta / 10) 1) with c₁Def
  set K₁ := max 0 (max (eventLossExponentB d Cv Cx) (terminalLogExponent d Cx Cv)) with K₁Def
  refine ⟨c₁, K₁, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonN, positiveN, named⟩ :=
    inputs beta Bq betaPositive BqNonnegative layers Cv CvOne Delta DeltaSmall
  obtain ⟨epsilonR, positiveR, -, radius⟩ :=
    Section92TruncationMemberFacts.exists_uniform_original_plus_log_tube_radius_facts d layers
      Gamma (layers : ℝ) Cv (by omega)
  refine ⟨min epsilonN (min epsilonR (min (1 / 4) (min (tubeThreshold d (max 1 (layers : ℝ)))
      (min (leafKernelMassEpsilonThreshold d hd Delta) (min (nonserialThreshold d)
        (Real.exp (-(terminalThreshold d Delta)))))))),
    lt_min positiveN (lt_min positiveR (lt_min (by norm_num) (lt_min (Real.exp_pos _)
      (lt_min (leafKernelMassEpsilonThreshold_pos d hd Delta) (lt_min (nonserialThreshold_pos d)
        (Real.exp_pos _)))))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer facts tau_same density_same rhoOne output noTwo separated admissible q ell before
    highest T horizon solutionBound
  -- the smallness of `ε`
  have smallN : p.epsilon ≤ epsilonN := small.trans (min_le_left _ _)
  have small₁ := small.trans (min_le_right _ _)
  have smallR : p.epsilon ≤ epsilonR := small₁.trans (min_le_left _ _)
  have small₂ := small₁.trans (min_le_right _ _)
  have smallQuarter : p.epsilon ≤ 1 / 4 := small₂.trans (min_le_left _ _)
  have small₃ := small₂.trans (min_le_right _ _)
  have smallTube₀ : p.epsilon ≤ tubeThreshold d (max 1 (layers : ℝ)) :=
    small₃.trans (min_le_left _ _)
  have small₄ := small₃.trans (min_le_right _ _)
  have smallLeaf₀ : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd Delta :=
    small₄.trans (min_le_left _ _)
  have small₅ := small₄.trans (min_le_right _ _)
  have smallNonserial : p.epsilon ≤ nonserialThreshold d := small₅.trans (min_le_left _ _)
  have smallTerminal₀ : p.epsilon ≤ Real.exp (-(terminalThreshold d Delta)) :=
    small₅.trans (min_le_right _ _)
  have tauLe : (input.tau.1 : ℝ) ≤ (Delta.1 : ℝ) := by
    rw [tau_same]
    exact_mod_cast tauRange
  have tauOne : (input.tau.1 : ℝ) ≤ 1 := tauLe.trans DeltaSmall.le
  have smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau :=
    smallLeaf₀.trans (leafKernelMassEpsilonThreshold_antitoneB d hd tauLe)
  have smallTerminal : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)) :=
    smallTerminal₀.trans (Real.exp_le_exp.mpr (neg_le_neg (terminalThreshold_monoB d tauLe)))
  have ellHiLe : source.molecule.data.layers.bounds.ellHi ≤ layers := by
    rw [← layersEq]
    exact ellHi_le_of_facts p capLayer source facts
  have smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau) :=
    smallTube₀.trans (tubeThreshold_antitoneB d (prefixClockHorizonB_nonneg source input.tau)
      (prefixClockHorizonB_le_layersB source input.tau ellHiLe tauOne))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  have epsilonOne : p.epsilon ≤ 1 := smallQuarter.trans (by norm_num)
  have finalTime : (p.finalTime : ℝ) ≤ (layers : ℝ) := by
    have tauOne' : (p.tau.1 : ℝ) ≤ 1 := by rw [← tau_same]; exact tauOne
    have same : (p.finalTime : ℝ) = (p.L : ℝ) * (p.tau.1 : ℝ) := by
      simp [Proposition325Parameters.finalTime, Proposition325Parameters.layerTime]
    rw [same, layersEq]
    calc (layers : ℝ) * (p.tau.1 : ℝ) ≤ (layers : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left tauOne' (Nat.cast_nonneg _)
      _ = (layers : ℝ) := mul_one _
  have radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx := by
    intro line
    rw [tau_same]
    exact radius p dimensionEq layersEq GammaEq smallR finalTime capLayer source facts
      source.molecule.wellFormed.linePathWellFormed line
  -- the fold parameter
  have gammaPositive : 0 < beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv)) :=
    mul_pos gamma0Positive (Real.rpow_pos_of_pos (zero_lt_one.trans_le logOne) _)
  have gammaUpper : beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv)) ≤ beta / 10 := by
    have powerOne : |Real.log p.epsilon| ^ (-(2 * Cv)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos logOne (by linarith)
    calc beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv)) ≤ beta / 10 * 1 :=
          mul_le_mul_of_nonneg_left powerOne gamma0Positive.le
      _ = beta / 10 := mul_one _
  have lossConstant : 2 * eventLossConstantB d (beta / 10) (input.tau.1 : ℝ) ≤ c₁ :=
    (mul_le_mul_of_nonneg_left (eventLossConstantB_monoB d gamma0Positive tauOne)
      (by norm_num)).trans (le_max_right _ _)
  have K₁Nonnegative : 0 ≤ K₁ := le_max_left _ _
  have lossExponent : eventLossExponentB d Cv Cx ≤ K₁ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have terminalExponent : terminalLogExponent d Cx Cv ≤ K₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have smallGoodFour : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg
      ((fourThreshold_le_goodFourThreshold d input.tau).trans (le_max_left _ _))))
  have smallFortyFour : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg ((le_max_left _ _).trans
      (le_max_right _ _))))
  -- the named inputs, the nodes and the terminal at every leaf
  have leafInputs := named p dimensionEq layersEq GammaEq smallN logSmall tauRange two f0 finite
    source constants input capLayer facts tau_same density_same rhoOne output noTwo separated
    admissible q ell before highest T horizon solutionBound smallTerminal
  have nodes := fun leaf : Leaf output.word =>
    linkEventCostB_fold_dispatchB p output leaf (normalThreeSelectCore output leaf) noTwo
      tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound
      (beta / 10) gamma0Positive Cv Cx CvNonneg logOne smallQuarter separated smallLeaf
      smallNonserial smallFour radiusBound
      (thirtyThreeAUniformTransfersB_derived p hd two f0 finite output leaf
        (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive _ gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound Cv smallTube)
      (goodThreeOtherUniformTransfersB_derived p hd two f0 finite output leaf
        (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive _ gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound Cv CvNonneg smallQuarter)
      (goodFourOtherUniformTransfersB_derived p hd two f0 finite output leaf
        (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive _ gammaPositive.le q
        ell before highest T horizon Bq BqNonnegative solutionBound Cv Cx smallGoodFour
        radiusBound)
      (fortyFourUniformTransfersB_of_run p hd two f0 finite output leaf
        (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive _ gammaPositive.le q
        ell before highest T horizon Bq BqNonnegative solutionBound Cv Cx smallFortyFour
        radiusBound)
      (threeExternalSlotsB_derived p output leaf (normalThreeSelectCore output leaf) noTwo)
      (fourLinkNearTransfersB_derived p hd two f0 finite output leaf
        (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive _ gammaPositive.le q
        ell before highest T horizon Bq BqNonnegative solutionBound Cv Cx smallGoodFour
        radiusBound)
      (canonicalLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
      (canonicalLinkAssignmentB_valid_of_core output leaf (normalThreeSelectCore output leaf))
  have terminals := fun leaf : Leaf output.word =>
    exists_weighted_terminal_ledger_transfer_and_boundBW p hd two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive
      (beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest T horizon Bq
      BqNonnegative solutionBound Cv Cx radiusBound smallTerminal
      ((leafInputs leaf).matchedTerminal _ gammaPositive.le Cx CxNonneg radiusBound)
  choose t terminal bound using terminals
  refine ⟨beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv)), gammaUpper,
    fun leaf => ledgerAssignmentB output leaf (normalThreeSelectCore output leaf),
    fun leaf => actualLedgerB output leaf (normalThreeSelectCore output leaf),
    fun leaf => linkEventCostB p output leaf (normalThreeSelectCore output leaf) noTwo
      (beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv))) Cv
      (p.epsilon ^ RawIncidence.upsilon d * |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv)
      Cx,
    t, fun leaf => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro leaf alpha choices orientations _ schedule theta n more
    exact (nodes leaf).2.1 alpha choices orientations schedule theta n more
  · intro leaf alpha choices orientations witness schedule theta
    exact terminal leaf alpha choices orientations witness schedule theta
  · intro leaf n below notLoss
    rw [actualLedgerB_count, pow_zero, ENNReal.ofReal_one]
    exact (nodes leaf).2.2.1 n below notLoss
  · intro leaf n below loss
    rw [actualLedgerB_count, pow_zero, mul_one]
    exact (nodes leaf).2.2.2 c₁ K₁ lossConstant lossExponent n below loss
  · intro leaf
    exact bound leaf c₁ K₁ (le_max_left _ _) K₁Nonnegative terminalExponent

/-- (Copy of
`Section92ActualLinkLedgerWitnessB.ledgerRouteNamedInputsBW_of_target`
on `PerLeafSourceFacts`.)
**The named inputs at witness choices from the terminal theorem**, for the
admissibility of the cell symmetrization. -/
theorem ledgerRouteNamedInputsBWF_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (target : MatchedEmptyTerminalWTargetB d hd) :
    LedgerRouteNamedInputsBWF d Gamma hd (SymmetrizedAdmissibleB d) := by
  intro beta Bq betaPositive BqNonnegative layers Cv CvOne Delta DeltaSmall
  refine ⟨1, one_pos, ?_⟩
  intro p dimensionEq _ _ _ logSmall tauRange two f0 finite source constants input _ _ tau_same
    density_same _ output noTwo _ admissible q ell before highest T horizon solutionBound
    smallTerminal leaf
  have tauOne : (p.tau.1 : ℝ) ≤ 1 :=
    (show (p.tau.1 : ℝ) ≤ (Delta.1 : ℝ) by exact_mod_cast tauRange).trans DeltaSmall.le
  exact ⟨fun gamma gammaNonnegative Cx CxNonnegative radiusBound =>
    target p dimensionEq tauOne logSmall two f0 finite source constants input tau_same density_same
      output leaf noTwo (admissible.1 leaf)
      (cellEmptyInvariantB_of_symmSource output leaf (admissible.2 leaf)) beta betaPositive Bq
      BqNonnegative q ell before highest T horizon solutionBound gamma gammaNonnegative Cv CvOne Cx
      CxNonnegative radiusBound smallTerminal⟩

/-- (Copy of
`Section92ActualLinkLedgerWitnessB.ledgerDeficitWitnessTransfersInputWS_of_target`
on `PerLeafSourceFacts`.)
**The deficit input at witness choices, for the outputs admissible for the
cell symmetrization, from the terminal theorem.** -/
theorem ledgerDeficitWitnessTransfersInputWSF_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (target : MatchedEmptyTerminalWTargetB d hd) :
    LedgerDeficitWitnessTransfersInputWSF d Gamma hd (SymmetrizedAdmissibleB d) :=
  ledgerDeficitWitnessTransfersInputWSF_of_matchedEmptyBWF d Gamma hd _
    (ledgerRouteNamedInputsBWF_of_target d Gamma hd target)

end Ledger

/-! ## The capped (9.81) leaf sum with the canonical deficit on the source facts -/

section Canonical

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
open Section92ActualNinePointTwoClosure Section92TruncationMemberFacts
open Section92TruncationMemberPerLeaf

/-- (Copy of
`Section92ActualNinePointTwoClosure.CappedLeafSumCanonicalAtS`
on `PerLeafSourceFacts`.)
**The capped (9.81) leaf bound with the canonical deficit on admissible
Outputs, at fixed constants and threshold.** Exactly `CappedLeafSumDeficitAt`
(same quantifiers, same order, same constants) with the extra premise
`Admissible output` right after `ThirtyThreeBSeparatedOnRestrictionCore output`,
and with the deficit of a leaf the number of its canonical unpaid empty ends
`#canonicalUnpaidB output leaf` (fixed, not existential). -/
def CappedLeafSumCanonicalAtSF (d Gamma : ℕ) (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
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
    PerLeafSourceFacts (p.fParameters capLayer) source →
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
`CappedLeafSumCanonicalAtSF` at the end. -/
def CappedLeafSumCanonicalInputSF (d Gamma : ℕ) (hd : 2 ≤ d)
    (Admissible : OutputAdmissibleB d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumCanonicalAtSF d Gamma hd Admissible beta Bq C₀ layers C954 Cv K₀ Delta
            epsilon0

/-- (Copy of
`Section92ActualNinePointTwoClosure.cappedLeafSumCanonicalInputS_of_ledgerDeficitWitnessTransfersWS`
on `PerLeafSourceFacts`.)
**The capped (9.81) leaf sum with the canonical deficit on admissible
Outputs, from the deficit ledger input at incoming-witness choices restricted to
them**: the proof of
`Section92ActualLinkWitnessDeficit2B.cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW`,
the restricted input being applied at the admissible Output; the per-leaf bound
`exists_actual_word_981_capped_per_leaf_ledger_canonicalWF` gives the leaf sum
with the canonical deficit directly. -/
theorem cappedLeafSumCanonicalInputSF_of_ledgerDeficitWitnessTransfersWSF (d Gamma : ℕ)
    (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
    (transfers : LedgerDeficitWitnessTransfersInputWSF d Gamma hd Admissible) :
    CappedLeafSumCanonicalInputSF d Gamma hd Admissible := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d (2 * Gamma) gamma Bq,
    nineEightyOneConstant_pos d (2 * Gamma) gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv (2 * K₁),
    nineEightyOneLogExponent_nonneg d layers C954 (by linarith), ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ :=
    exists_actual_word_981_capped_per_leaf_ledger_canonicalWF layers Gamma Delta Cv beta gamma hd
      betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-(c₁ ^ 2))) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer facts tau_same density_same rhoOne output noTwo separated admissible count954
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
      logSmall tauRange two f0 finite source constants input capLayer facts tau_same density_same
      rhoOne output noTwo separated admissible q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer facts
  obtain ⟨_sides, bound⟩ := perOutput output noTwo separated tau_same tauRange q ell before highest
    T horizon Bq BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁
    K₁Nonnegative logLarge BqLog links ledger cost t canonical transfer terminal unitNodes
    lossNodes terminalBound count954 (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf)
  exact bound schedule X one

end Canonical

/-! ## The sector input on the Outputs without O-born empty ends -/

section NoOBorn

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualCandidateLeafSum Section92ActualNinePointTwoAssembly
open Section92ActualLinkDeficitAbsorptionB
open Section92ActualNinePointTwoDeficitAssembly Section92ActualOBornEmptyEnds
open scoped ENNReal BigOperators
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualWordComponentFactorB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section92ActualNinePointTwoNoOBornAssembly Section92TruncationMemberFacts

/-- (Copy of
`Section92ActualNinePointTwoNoOBornAssembly.CappedLeafSumDeficitAtNB`
on `PerLeafSourceFacts`.)
`CappedLeafSumDeficitAt` on the Outputs without O-born empty ends: exactly
`CappedLeafSumDeficitAt` (same quantifiers, same order, same constants), with the extra premise
`NoOBornEmptyEndCore output` (no deletion prefix of the word splices an empty end) right after
`ThirtyThreeBSeparatedOnRestrictionCore output`. -/
def CappedLeafSumDeficitAtNBF (d Gamma : ℕ) (hd : 2 ≤ d) (beta Bq C₀ : ℝ) (layers C954 : ℕ)
    (Cv K₀ : ℝ) (Delta : PositiveLayerWidth) (epsilon0 : ℝ) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
    p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L),
    PerLeafSourceFacts (p.fParameters capLayer) source →
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
    1 ≤ source.definition71Rho →
  ∀ (output : PerLeafCore constants input)
    (_noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    ThirtyThreeBSeparatedOnRestrictionCore output →
    NoOBornEmptyEndCore output →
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

/-- **Named input (i) with deficits on the Outputs without O-born empty ends.** The quantifiers
and constants of `CappedLeafSumDeficitInput`, with `CappedLeafSumDeficitAtNBF` at the end. -/
def CappedLeafSumDeficitInputNBF (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumDeficitAtNBF d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0

/-- (`CappedLeafSumDeficitAtNB` with the source membership replaced by an arbitrary source
predicate `Source p capLayer source`; the published one is the case
`Source p capLayer source = (F ∨ bounded F^err at p.fParameters capLayer)`.)
`CappedLeafSumDeficitAt` on the Outputs without O-born empty ends: exactly
`CappedLeafSumDeficitAt` (same quantifiers, same order, same constants), with the extra premise
`NoOBornEmptyEndCore output` (no deletion prefix of the word splices an empty end) right after
`ThirtyThreeBSeparatedOnRestrictionCore output`. -/
def CappedLeafSumDeficitAtNBOn
    (Source : ∀ p : Proposition325Parameters, PositiveCumulantLayerIndex p.L →
      InitialGainMolecule → Prop)
    (d Gamma : ℕ) (hd : 2 ≤ d) (beta Bq C₀ : ℝ) (layers C954 : ℕ)
    (Cv K₀ : ℝ) (Delta : PositiveLayerWidth) (epsilon0 : ℝ) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
    p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L),
    Source p capLayer source →
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
    1 ≤ source.definition71Rho →
  ∀ (output : PerLeafCore constants input)
    (_noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    ThirtyThreeBSeparatedOnRestrictionCore output →
    NoOBornEmptyEndCore output →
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

/-- (`CappedLeafSumDeficitInputNB` for an arbitrary source predicate.)
**Named input (i) with deficits on the Outputs without O-born empty ends.** The quantifiers
and constants of `CappedLeafSumDeficitInput`, with `CappedLeafSumDeficitAtNB` at the end. -/
def CappedLeafSumDeficitInputNBOn
    (Source : ∀ p : Proposition325Parameters, PositiveCumulantLayerIndex p.L →
      InitialGainMolecule → Prop)
    (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumDeficitAtNBOn Source d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta
            epsilon0

end NoOBorn

/-! ## The sector input through the cell symmetrization -/

section Symmetrized

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualNinePointTwoNoOBornAssembly Section92ActualOBornEmptyEnds
open Section92ActualPerLeafRateB
open Section92ActualLinkEmptyMatchingB Section92ActualLinkLedgerWitnessB
open Section92ActualCellSymmetrization
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open scoped ENNReal BigOperators
open Section92ActualNinePointTwoClosure Section92TruncationMemberFacts

/-- (Copy of
`Section92ActualNinePointTwoClosure.cappedLeafSumDeficitInputNB_of_ledgerDeficitWitnessTransfersWS`
on `PerLeafSourceFacts`.)
**Goal 1: the capped (9.81) sector input with deficits on the Outputs without
O-born empty ends, from the deficit ledger input at incoming-witness choices
restricted to the Outputs admissible for the cell symmetrization.** Constants:
`C₀` of the restricted bridge; `K₀` of the restricted bridge at the (9.54)
constant `max 1 C954`; the threshold the minimum of the restricted bridge's and of
the threshold below which `|log ε| ^ (K₀ n) ε ^ (υ n) ≤ 1`. At an Output core
`output` without O-born empty ends (with the (9.23) gaps and the (9.54) counts
at `C954`) the restricted bridge is applied to `output.symmetrize hε`; the deficit
of a leaf is `#canonicalUnpaidB output leaf`, with its side conditions
`canonicalUnpaid_bounds_of_facts`. -/
theorem cappedLeafSumDeficitInputNBF_of_ledgerDeficitWitnessTransfersWSF (d Gamma : ℕ)
    (hd : 2 ≤ d)
    (transfers : LedgerDeficitWitnessTransfersInputWSF d Gamma hd (SymmetrizedAdmissibleB d)) :
    CappedLeafSumDeficitInputNBF d Gamma hd := by
  have canonical := cappedLeafSumCanonicalInputSF_of_ledgerDeficitWitnessTransfersWSF d Gamma hd
    (SymmetrizedAdmissibleB d) transfers
  intro beta Bq betaPositive BqNonnegative
  obtain ⟨C₀, C₀Positive, perLayers⟩ := canonical beta Bq betaPositive BqNonnegative
  refine ⟨C₀, C₀Positive, fun layers C954 Cv CvOne => ?_⟩
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers layers (max 1 C954) Cv CvOne
  refine ⟨K₀, K₀Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonG, positiveG, -, goodPayment⟩ :=
    exists_log_good_payment K₀ (upsilon d) K₀Nonnegative (upsilon_pos d)
  refine ⟨min epsilonC epsilonG, lt_min positiveC positiveG, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer facts tau_same density_same rhoOne output noTwo separated noOBorn count954 q
    ell before highest T horizon solutionBound schedule
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallG : p.epsilon ≤ epsilonG := small.trans (min_le_right _ _)
  have logPositive : 0 < |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  -- the symmetrized core: admissible, with the (9.23) gaps and the (9.54) counts at `max 1 C954`
  have separated' := thirtyThreeBSeparatedOnRestrictionCore_symmetrize epsilonPositive output
    separated
  have admissible' : SymmetrizedAdmissibleB d (output.symmetrize epsilonPositive) :=
    ⟨fun leaf => noOBorn (output.symmetrizeLeafEquiv epsilonPositive leaf),
      fun leaf w s => output.symmetrize_mem_originalCell_subst epsilonPositive leaf w s⟩
  have count954' : ∀ leaf : Leaf (output.symmetrize epsilonPositive).word,
      Eq954LeafCountBoundCore (max 1 C954) (output.symmetrize epsilonPositive) leaf :=
    fun leaf => eq954LeafCountBoundCore_symmetrize epsilonPositive output (le_max_left _ _) leaf
      (eq954LeafCountBoundCore_mono (le_max_right _ _)
        (count954 (output.symmetrizeLeafEquiv epsilonPositive leaf)))
  refine ⟨fun leaf => (canonicalUnpaidB output leaf).card,
    fun leaf => canonicalUnpaid_bounds_of_facts output leaf facts, fun X one => ?_⟩
  have YNonnegative : 0 ≤ (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount :=
    pow_nonneg (mul_nonneg C₀Positive.le (NNReal.coe_nonneg _)) _
  have ZNonnegative : 0 ≤ ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  refine (cappedAt p dimensionEq layersEq GammaEq smallC logSmall tauRange two f0 finite source
    constants input capLayer facts tau_same density_same rhoOne
    (output.symmetrize epsilonPositive) noTwo separated' admissible' count954' q ell before
    highest T horizon solutionBound schedule X one).trans ?_
  rw [← (output.symmetrizeLeafEquiv epsilonPositive).sum_comp]
  refine Finset.sum_le_sum fun leaf _ => ENNReal.ofReal_le_ofReal ?_
  rw [output.symmetrize_badCount epsilonPositive leaf,
    canonicalUnpaidB_symmetrize epsilonPositive output leaf]
  exact leafScalar_le_of_goodCount_le epsilonPositive logPositive
    (goodPayment p.epsilon epsilonPositive smallG) _
    (output.symmetrize_goodCount epsilonPositive leaf) _ _ YNonnegative ZNonnegative

end Symmetrized

/-! ## The sector input holds on the source facts -/

section Holds

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoNoOBornAssembly
open Section92ActualMatchedEmptyTerminalProof2B Section92ActualLinkLedgerWitnessB
open Section92Eq954InputsB Section92TruncationMemberFacts

/-- **The per-leaf (9.81) sector input holds for every source with the facts**
`PerLeafSourceFacts`: the analogue of
`Section92ActualNinePointTwoClosure.ninePointTwoPerLeafInputsBoundedDeficitNB_holds`
(sector part), through the proved terminal theorem `matchedEmptyTerminalWTarget`. -/
theorem cappedLeafSumDeficitInputNBF_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    CappedLeafSumDeficitInputNBF d Gamma hd :=
  cappedLeafSumDeficitInputNBF_of_ledgerDeficitWitnessTransfersWSF d Gamma hd
    (ledgerDeficitWitnessTransfersInputWSF_of_target d Gamma hd
      (matchedEmptyTerminalWTarget d hd))

/-- **The named inputs of the per-leaf chain on the source facts**: the sector input
`CappedLeafSumDeficitInputNBF` and the (9.54) counts of
`NinePointTwoPerLeafInputsBoundedDeficitNB`. -/
structure NinePointTwoPerLeafInputsBoundedDeficitNBF (d Gamma : ℕ) (hd : 2 ≤ d) : Prop where
  sector : CappedLeafSumDeficitInputNBF d Gamma hd
  eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954
  eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
    Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954

/-- **The named inputs of the per-leaf chain hold on the source facts**: the analogue of
`Section92ActualNinePointTwoClosure.ninePointTwoPerLeafInputsBoundedDeficitNB_holds`. -/
theorem ninePointTwoPerLeafInputsBoundedDeficitNBF_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    NinePointTwoPerLeafInputsBoundedDeficitNBF d Gamma hd :=
  ⟨cappedLeafSumDeficitInputNBF_holds d Gamma hd, eq954RegularInput_exists d,
    eq954ErrorInputOn_exists d⟩

/-- **The sector input for every source predicate that yields the facts**, under the
standing hypothesis `2 ≤ Λ_k` of the chain. The constants are those of the facts
version. -/
theorem cappedLeafSumDeficitInputNBOn_of_facts {d Gamma : ℕ} {hd : 2 ≤ d}
    (Source : ∀ p : Proposition325Parameters, PositiveCumulantLayerIndex p.L →
      InitialGainMolecule → Prop)
    (toFacts : ∀ (p : Proposition325Parameters),
      (∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k) →
      ∀ (capLayer : PositiveCumulantLayerIndex p.L) (source : InitialGainMolecule),
        Source p capLayer source → PerLeafSourceFacts (p.fParameters capLayer) source)
    (input : CappedLeafSumDeficitInputNBF d Gamma hd) :
    CappedLeafSumDeficitInputNBOn Source d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  obtain ⟨C₀, C₀Positive, perLayers⟩ := input beta Bq betaPositive BqNonnegative
  refine ⟨C₀, C₀Positive, fun layers C954 Cv CvOne => ?_⟩
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers layers C954 Cv CvOne
  refine ⟨K₀, K₀Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilon0, positive0, bound⟩ := perWidth Delta DeltaSmall
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member
  exact bound p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source
    constants input capLayer (toFacts p two capLayer source member)

/-- **The sector input holds for every source predicate that yields the facts.** -/
theorem cappedLeafSumDeficitInputNBOn_holds (d Gamma : ℕ) (hd : 2 ≤ d)
    (Source : ∀ p : Proposition325Parameters, PositiveCumulantLayerIndex p.L →
      InitialGainMolecule → Prop)
    (toFacts : ∀ (p : Proposition325Parameters),
      (∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k) →
      ∀ (capLayer : PositiveCumulantLayerIndex p.L) (source : InitialGainMolecule),
        Source p capLayer source → PerLeafSourceFacts (p.fParameters capLayer) source) :
    CappedLeafSumDeficitInputNBOn Source d Gamma hd :=
  cappedLeafSumDeficitInputNBOn_of_facts Source toFacts
    (cappedLeafSumDeficitInputNBF_holds d Gamma hd)

/-- **The per-leaf (9.81) sector input for the truncation-error sources**
`ExactIsFTruncationErrorRepresentative (p.fParameters capLayer)` (Definition 3.20(4)). -/
theorem cappedLeafSumDeficitInputNBTruncation_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    CappedLeafSumDeficitInputNBOn
      (fun p capLayer source =>
        source.ExactIsFTruncationErrorRepresentative (p.fParameters capLayer))
      d Gamma hd :=
  cappedLeafSumDeficitInputNBOn_holds d Gamma hd _
    (fun p two capLayer _source truncation =>
      PerLeafSourceFacts.of_truncation_fParameters p two capLayer truncation)

/-- **The per-leaf (9.81) sector input for the three families** `F`, bounded `F^err` and
`F^trc.err` at `p.fParameters capLayer`. -/
theorem cappedLeafSumDeficitInputNBThreeFamilies_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    CappedLeafSumDeficitInputNBOn
      (fun p capLayer source =>
        source.ExactIsFRepresentative (p.fParameters capLayer) ∨
          source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer) ∨
          source.ExactIsFTruncationErrorRepresentative (p.fParameters capLayer))
      d Gamma hd :=
  cappedLeafSumDeficitInputNBOn_holds d Gamma hd _
    (fun p two capLayer _source member => PerLeafSourceFacts.of_any p two capLayer member)

/-- **The faithfulness bridge**: the sector input on the facts gives the published
`CappedLeafSumDeficitInputNB` (a regular or bounded error source has the facts). -/
theorem cappedLeafSumDeficitInputNB_of_NBF {d Gamma : ℕ} {hd : 2 ≤ d}
    (input : CappedLeafSumDeficitInputNBF d Gamma hd) :
    CappedLeafSumDeficitInputNB d Gamma hd :=
  cappedLeafSumDeficitInputNBOn_of_facts
    (fun p capLayer source =>
      source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer))
    (fun _p _two _capLayer _source member => PerLeafSourceFacts.of_member member) input

/-- The published sector input, re-derived through the chain on the facts. -/
theorem cappedLeafSumDeficitInputNB_holds_of_facts (d Gamma : ℕ) (hd : 2 ≤ d) :
    CappedLeafSumDeficitInputNB d Gamma hd :=
  cappedLeafSumDeficitInputNB_of_NBF (cappedLeafSumDeficitInputNBF_holds d Gamma hd)

end Holds

end

end Boltzmann.Estimates.Section92TruncationMemberInputs
