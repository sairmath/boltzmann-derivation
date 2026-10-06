module

public import Boltzmann.Estimates.Section92ActualLinkEmptyMatchingB

/-!
# The ledger input with the canonical deficit

Locked arXiv:2408.07818v3: the per-leaf (9.81) and the paragraph after it
(printed p. 90), Definition 9.4(3f) (p. 84), Definition 3.20(1c) (p. 31) and
Definition 7.1 (p. 62).

The ledger input `LedgerWeightedNodeTerminalTransfersInput` asks for NO unpaid
good empty end, which fails for a leaf target with an initial-link tree of
atom-free lines (`Section92ActualLinkDeficitAbsorptionB`). The deficit variant
fixes the unpaid set of every leaf to the canonical one, `canonicalUnpaidB` (one
root per atom-free initial-link tree, `Section92ActualLinkEmptyMatchingB`).

## What is proved

* `exists_actual_word_981_capped_per_leaf_ledger_canonicalB`: the per-leaf
  (9.81) bound of `exists_actual_word_981_capped_per_leaf_ledgerB` for ledgers
  whose unpaid set is the canonical one, with the deficit
  `D leaf = #canonicalUnpaidB` in the epsilon exponent and the two side
  conditions `2 D ≤ #good`, `2 D ≤ ρ` of the deficit absorption ATTACHED (proved
  from the source's membership in `F` or bounded `F^err`).
* `LedgerDeficitWeightedNodeTerminalTransfersInput`: the deficit ledger input
  (`LedgerWeightedNodeTerminalTransfersInput` with `unpaid = canonicalUnpaidB`
  instead of `unpaid = ∅`).

## Nonclaims

No transfer is produced, and the deficit leaf-sum head is not stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkDeficitInputB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB AnglesB OrientationsB)
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB
open Section92ActualLinkEmptyMatchingB
open scoped ENNReal BigOperators

noncomputable section

section PerLeaf

variable {d : ℕ}

/-- **The per-leaf (9.81) bound with the canonical deficit.** The statement of
`exists_actual_word_981_capped_per_leaf_ledgerB` for ledgers whose unpaid set is
`canonicalUnpaidB`: every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - D) - (d-1)#bad) (C Δ)^m ∏ X_e^d` with
`D = #canonicalUnpaidB`, `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`,
and `2 D ≤ #good`, `2 D ≤ ρ` at every leaf. -/
theorem exists_actual_word_981_capped_per_leaf_ledger_canonicalB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ leaf : Leaf output.word, (ledger leaf).unpaid = canonicalUnpaidB output leaf) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d)
            (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
              (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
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
                        (ledger leaf).count n)) →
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
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          (∀ leaf : Leaf output.word,
            2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf ∧
              2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho) ∧
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((canonicalUnpaidB output leaf).card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, ledgerBound⟩ := exists_actual_word_981_capped_per_leaf_ledgerB
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, oneB, perOutput⟩ := ledgerBound p dimensionEq layersEq GammaEq small two f0 finite
    source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t canonical transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound
  refine ⟨fun leaf => canonicalUnpaid_bounds_of_member output leaf member, ?_⟩
  intro sourceSchedule X one
  refine (perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge
    BqLog a ledger cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound sourceSchedule X one).trans_eq ?_
  refine Finset.sum_congr rfl fun leaf _ => ?_
  rw [canonical leaf]

end PerLeaf

/-! ## The deficit ledger input -/

section Inputs

open Section92ActualNinePointTwoAssembly Section92ActualLeafCountsB
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The deficit ledger input**: `LedgerWeightedNodeTerminalTransfersInput` with
the unpaid set of every leaf fixed to the canonical one (`canonicalUnpaidB`: one
root per initial-link tree of atom-free lines of the leaf target) instead of
`∅`. Per leaf a multi-link assignment, a ledger, one node cost function and one
terminal cost, with the node transfers, the terminal transfer and the unit-node,
loss-node and terminal bounds of `sector_constant_le_nineEightyOneB_ledger`. -/
def LedgerDeficitWeightedNodeTerminalTransfersInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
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
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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

end Inputs

end

end Boltzmann.Estimates.Section92ActualLinkDeficitInputB
