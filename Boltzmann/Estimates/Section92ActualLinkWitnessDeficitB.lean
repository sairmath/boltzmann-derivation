module

public import Boltzmann.Estimates.Section92ActualLinkDeficitInputB

/-!
# The deficit ledger input at incoming-witness choices

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral and the
fold (9.72)–(9.80), the per-leaf (9.81) and the paragraph after it (printed
pp. 88–90), Definition 9.4(3f) (p. 84) and the initial-link factor (3.9) (p. 33).

At a selected O node of the extended fold, `choices.1` is an arbitrary old free
edge, used as the anchor of the deleted atom; when it is an empty end the
payment of the matched empty ends (integrating their coordinates first) is not
available. The (9.75) assembly applies the per-leaf sector bound only at the
geometry of `wordReorderGraphB`, whose choices satisfy the literal incoming-pair
readback `IncomingWitnessB` (`MixedFixedRootCompositionThirtyThreeBSpine`), and
the outer integral `Section92ActualLinkWeightedOuterB` already carries that
premise. So the node and terminal transfers of the deficit ledger input are only
needed at witness choices.

## What is proved

Nothing: this module states the witness variant of the deficit ledger input,

* `LedgerDeficitWitnessTransfersInputW`: `LedgerDeficitWeightedNodeTerminalTransfersInput`
  (`Section92ActualLinkDeficitInputB`) with the node transfers and the terminal
  transfer required only at choices and orientations satisfying
  `IncomingWitnessB`; every other field (the canonical unpaid sets, the unit-node,
  loss-node and terminal bounds, all quantifiers and constants) is identical.

## Nonclaims

No transfer is produced. The consumers (the witness variants of the outer
integral, of the (9.75) assembly, of the per-leaf (9.81) bounds and the bridge to
Theorem 1) are in `Section92ActualLinkWitnessDeficit2B`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWitnessDeficitB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB AnglesB OrientationsB IncomingWitnessB)
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB
open Section92ActualLinkEmptyMatchingB
open Section92ActualNinePointTwoAssembly Section92ActualLeafCountsB
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

/-- **The deficit ledger input at incoming-witness choices**:
`LedgerDeficitWeightedNodeTerminalTransfersInput` with the node transfers and the
terminal transfer required only at choices and orientations of the extended
co-spine satisfying the literal incoming-pair readback `IncomingWitnessB` (the
choices at which the (9.75) assembly applies the per-leaf sector bound, those of
`wordReorderGraphB`). Per leaf a multi-link assignment, a ledger with the
canonical unpaid set, one node cost function and one terminal cost, with the
unit-node, loss-node and terminal bounds of
`sector_constant_le_nineEightyOneB_ledger`, unchanged. -/
def LedgerDeficitWitnessTransfersInputW (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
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
          (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
            source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
          input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
          1 ≤ source.definition71Rho →
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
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

end

end Boltzmann.Estimates.Section92ActualLinkWitnessDeficitB
