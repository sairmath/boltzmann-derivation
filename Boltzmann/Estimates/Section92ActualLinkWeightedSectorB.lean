module

public import Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB
public import Boltzmann.Estimates.Section92ActualLinkWeighted975AssemblyB
public import Boltzmann.Estimates.Section92ActualNinePointTwoAssembly

/-!
# The link-weighted word sector of a leaf and the per-leaf (9.81) bound

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral and
the fold (9.72)–(9.80), the per-leaf (9.81) bound (printed pp. 88–90), the
initial-link factor (3.9) (p. 33) and the remark before (9.78) (p. 89).

* `actual_word_sector_le_weighted_terminal_costB`: weighted node transfers from
  the weight `weight j` to `weight (j + 1)` with costs `cost j`, an initial
  weight at most one and a weighted terminal transfer of cost `t` (the
  terminal integrating the test times `weight N` times a terminal factor `T`)
  bound the remaining operator of the Gaussian test times `weight N · T` by
  the restored source constant times the node costs times `t`: the weighted
  analog of `actual_word_sector_le_terminal_costB`.
* `wordPairing_link_weighted_le_terminal_costB`: **the weighted sector bound of
  a leaf** in the exact shape that the link-weighted assemblies consume
  (`exists_actual_word_975_capped_assembly_of_weighted_sectorB`): for a link
  assignment `a` (`Section92ActualLinkAssignmentB`), the word pairing of
  `sourceLinkWeightB input a.links · sectorSpeedGaussianTestB` is at most
  `ofReal (gain · (Bq + 1) ^ lineCount) · ∏ cost · t` at every lattice label,
  choice, orientation, schedule and angle; on the support of the fold's test
  the source link weight at the restored state is `weight N · terminalFactor`.
* `exists_actual_word_981_capped_per_leaf_weightedB`: the per-leaf (9.81)
  bound of `exists_actual_word_981_capped_per_leafB` from the WEIGHTED node and
  terminal transfers of a link assignment per leaf, with the same unit-node,
  loss-node and terminal bounds (the initial-link gains enter through the
  weighted costs).
* `WeightedNodeTerminalTransfersInput`, `cappedLeafSumInput_of_weightedTransfers`:
  the weighted analog of `NodeTerminalTransfersInput` and
  `cappedLeafSumInput_of_transfers` of the final Section 9.2 assembly
  (`Section92ActualNinePointTwoAssembly`): the link route supplies its one
  analytic field `CappedLeafSumInput`.

## Nonclaims

No node or terminal transfer and no link assignment is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedSectorB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualSelectedAtomsB
open Section92ActualWordPairingB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventSectorB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedPaymentB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedTerminalB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The weighted word sector with a terminal cost -/

section Sector

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted extended word sector for node costs and a terminal cost.**
Weighted node transfers from `weight j` to `weight (j + 1)` with costs
`cost j`, an initial weight at most one, and a weighted terminal transfer of
cost `t` with terminal factor `T`, all at every lattice label, choice,
orientation, schedule and angle, bound the remaining operator of the fold's
Gaussian test times `weight N · T` by the restored source constant times the
node costs times `t`. -/
theorem actual_word_sector_le_weighted_terminal_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ)
    (weight : ℕ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (initialOne : ∀ original, weight 0 original ≤ 1)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (weight n) (weight (n + 1)) n
        more (cost n))
    (terminalFactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv
        (weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
        terminalFactor t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
          (targetFullCore output leaf) d p.epsilon theta
          (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
              (weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2 *
                terminalFactor obs.2)) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations schedule theta
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let C₀ := ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  -- The actual masked restored source starts the weighted fold.
  have initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta q ell before highest 0
      (Or.inr rfl)).1 gamma (fun original => G original * weight 0 original) C₀ := by
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    intro scalar state
    change G state * weight 0 state ≤ _
    have restored := (actual_restored_initial_gaussian_inventoryB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq gamma betaNonnegative
        gammaUpper alpha Cv q ell before highest state).1
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at restored
    exact (mul_le_of_le_one_right' (initialOne state)).trans
      (by simpa only [G, C₀] using restored)
  -- The weighted node transfers fold it to the terminal index; the terminal closes it.
  have inventory := gaussian_inventory_of_weighted_transfersB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      weight cost (transfer alpha choices orientations schedule theta) C₀ initial n guard
  have final := terminal alpha choices orientations schedule theta
    (C₀ * ∏ j ∈ Finset.range n, cost j) inventory
  have identity := covered_speed_gaussian_actual_terminal_integralB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ original => weight n original * terminalFactor original)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d p.epsilon theta
      (fun obs => G obs.2 * (weight n obs.2 * terminalFactor obs.2)) ≤ _
  rw [identity]
  refine final.trans_eq ?_
  rw [mul_comm]

/-- **The link-weighted sector bound of a leaf.** For a link assignment `a`,
weighted node transfers from `a.weight j` to `a.weight (j + 1)` with costs
`cost j` and a weighted terminal transfer of cost `t` with the terminal
factor of `a`, all at every lattice label, choice, orientation, schedule and
angle, bound the word pairing of `sourceLinkWeightB input a.links ·
sectorSpeedGaussianTestB` (the per-leaf premise of the link-weighted
assemblies) by `ofReal (gain · (Bq + 1) ^ lineCount) · ∏ cost · t`. -/
theorem wordPairing_link_weighted_le_terminal_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ) (a : LinkAssignmentB output leaf select)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n) (a.weight (n + 1))
        n more (cost n))
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
        a.terminalFactor t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (fun obs => sourceLinkWeightB input a.links obs.2 *
            Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
              p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
                alpha Cv obs) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations schedule theta
  rw [wordPairing_link_weighted_eq_unweightedB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest a.links]
  have same : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq alpha Cv obs.2 *
        sourceLinkWeightB input a.links (ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon obs.2)) =
      (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2 *
          a.terminalFactor obs.2)) := by
    funext obs
    by_cases zero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [sourceLinkWeightB_restored_eq_assignmentB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest a obs.2 zero]
  rw [same]
  exact actual_word_sector_le_weighted_terminal_costB p hd two f0 finite output leaf select noTwo
    beta betaNonnegative gamma gammaUpper q ell before highest Bq Cv a.weight
    (fun original => (congrFun a.weight_zero original).le) cost transfer a.terminalFactor t
    terminal alpha choices orientations schedule theta

end Sector

/-! ## The per-leaf (9.81) bound from the link-weighted fold -/

section PerLeaf

variable {d : ℕ}

/-- **The per-leaf (9.81) bound on the capped sector, from the link-weighted fold.**
The statement of `exists_actual_word_981_capped_per_leafB` with its node and terminal
transfers WEIGHTED by a link assignment `a leaf` per leaf (`Section92ActualLinkAssignmentB`):
the node transfers run from `(a leaf).weight n` to `(a leaf).weight (n + 1)` and the
terminal transfer integrates the terminal factor of `a leaf`; the unit-node, loss-node and
terminal bounds are unchanged. One epsilon threshold
is chosen before all parameters; for every source the SAME full-speed `B` of
Proposition 9.8 pays every omitted clock domain once. For every output, with
the Definition 9.4 selection on every leaf, node transfers and a terminal
transfer at the fold parameter `gammaFold` with the (9.78) costs of
`sector_constant_le_nineEightyOneB` (unit nodes at most `1`; every other node,
weighted by its block's initial-gain weight, at most `c₁ · |log ε| ^ K₁` times
its factor; the terminal, weighted by the gain weights of the first block and
the empty ends, at most `(c₁ · |log ε| ^ K₁) ^ (1 + #ee)` times the factor of
the first block and the empty-end factors), the (9.54) counts, the two extended counts
`UnselectedSourceAtomsCountB` and `UnselectedTerminalsCountB`, `1 ≤ ρ`, the line
count `lineCount ≤ 2 · atomCount + #ee` of every leaf and `Bq + 1 ≤ |log ε|`,
the normalized original integral of the
radius-and-cap restricted covered payload is at most the sum over the word
leaves of
`|log ε| ^ (K (ρ + #good)) · ε ^ (υ · #good - (d - 1) · #bad) · (C Δ) ^ m ·
∏ X_e ^ d`, with `C = nineEightyOneConstant d Γ γ Bq` (no layer count) and
`K = nineEightyOneLogExponent d layers C954 Cv K₁`. -/
theorem exists_actual_word_981_capped_per_leaf_weightedB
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
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            LinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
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
                cost leaf n ≤ 1) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n)) →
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
                  emptyEndFactorCore output leaf e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, assembly⟩ :=
    Section92ActualLinkWeighted975AssemblyB.exists_actual_word_975_capped_assembly_of_weighted_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 :=
    smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a cost t
    transfer terminal unitNodes lossNodes terminalBound count954 sourceCount terminalCount
    rhoPositive linesBound sourceSchedule X one
  -- The sector constant of every leaf.
  let Csec := fun leaf : Leaf output.word =>
    ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost leaf j) * t leaf
  have sectorConstant := fun leaf : Leaf output.word =>
    sector_constant_le_nineEightyOneB output leaf epsilonPositive epsilonOne logOne Bq
      BqNonnegative c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 (cost leaf) (t leaf)
      (unitNodes leaf) (lossNodes leaf) (terminalBound leaf) (count954 leaf) rhoPositive
      (linesBound leaf)
  have finiteSec : ∀ leaf, Csec leaf ≠ ⊤ := fun leaf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sectorConstant leaf)
  have sectors := fun leaf : Leaf output.word =>
    wordPairing_link_weighted_le_terminal_costB p dimension two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo beta betaPositive.le gammaFold gammaFoldUpper q
      ell before highest Bq Cv (a leaf) (cost leaf) (transfer leaf) (t leaf) (terminal leaf)
  have bound := perOutput output (normalThreeSelectCore output) noTwo separated tau_same q ell
    before highest T horizon Bq BqNonnegative solutionBound (fun leaf => (a leaf).links) Csec
    finiteSec sectors sourceSchedule X one
  refine bound.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  -- The per-leaf term.
  set L := |Real.log p.epsilon| with LDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set e := upsilon d * (g : ℝ) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ) with eDef
  set spine := (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2
    with spineDef
  set omitted := (Finset.univ : Finset source.molecule.data.incidence.Atom) \
    Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
      (normalThreeSelectCore output leaf) noTwo with omittedDef
  set u := (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card
    with uDef
  set P := ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d with PDef
  set σ' := max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal with σDef
  set KB := clockLogExponent d layers Cv with KBDef
  set a := 1 + 8 * (d : ℝ) * max 0 Cv with aDef
  set Ks := (K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ) with KsDef
  set cc := clockConstant Gamma gamma with ccDef
  set c₃ := (6 * Real.exp (2 * Real.pi)) ^ (5 * d) with c₃Def
  set Δ := (Delta.1 : ℝ) with ΔDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have ΔNonnegative : 0 ≤ Δ := NNReal.coe_nonneg _
  have ccNonnegative : 0 ≤ cc := clockConstant_nonneg Gamma gamma
  have KBNonnegative : 0 ≤ KB := clockLogExponent_nonneg d layers Cv
  have aNonnegative : 0 ≤ a := by
    have : 0 ≤ max 0 Cv := le_max_left 0 Cv
    have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have σOne : 1 ≤ σ' := le_max_left _ _
  have c₃Nonnegative : 0 ≤ c₃ := pow_nonneg (by positivity) _
  have PNonnegative : 0 ≤ P :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  have epsilonPowerNonnegative : 0 ≤ p.epsilon ^ e := Real.rpow_nonneg epsilonPositive.le e
  have AbNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m := pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The clock payment of Proposition 9.8.
  have tauLe : input.tau.1 ≤ Delta.1 := by rw [tau_same]; exact tauRange
  have clock := clocks input.tau tauLe omitted
  -- The collision sphere mass of the selected terminals.
  have selectedCard :
      (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤ m := by
    rw [Section92ActualSelectedAtomsB.card_selectedTerminalComponentsB,
      ← Section92ActualSelectedAtomsB.card_selectedAtomsB]
    have mapped : (Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
        (normalThreeSelectCore output leaf) noTwo).card =
        (Section92ActualSelectedAtomsB.selectedAtomsB spine).card := Finset.card_map _
    rw [← mapped]
    calc
      _ ≤ (Finset.univ : Finset source.molecule.data.incidence.Atom).card := Finset.card_le_univ _
      _ = m := by simp [mDef]
  have sphere : (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      spine) => HardSphere.collisionSphereMeasure d)) Set.univ ≤ ENNReal.ofReal (σ' ^ m) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have sphereLe : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal σ' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (HardSphere.collisionSphereMeasure d) Set.univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have oneLe : 1 ≤ ENNReal.ofReal σ' := ENNReal.one_le_ofReal.mpr σOne
    calc
      HardSphere.collisionSphereMeasure d Set.univ ^
          (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤
          ENNReal.ofReal σ' ^
            (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card :=
        pow_le_pow_left₀ zero_le sphereLe _
      _ ≤ ENNReal.ofReal σ' ^ m := pow_le_pow_right₀ oneLe selectedCard
      _ = ENNReal.ofReal (σ' ^ m) := (ENNReal.ofReal_pow (zero_le_one.trans σOne) m).symm
  -- The (9.54) counts of the clock and end-radius exponents.
  have counts := count954 leaf
  have omittedCount : (omitted.card : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : omitted.card ≤ 3 * C954 * (g + ρ) := by
      have bound := sourceCount leaf
      have head := counts.notNormalThree_le
      have deleted := counts.deleted_le
      calc
        omitted.card ≤ 2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf :=
          bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) deleted
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have terminalCountReal : (u : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : u ≤ 3 * C954 * (g + ρ) := by
      have bound := terminalCount leaf
      have head := counts.notNormalThree_le
      have empty := counts.emptyEnd_le
      calc
        u ≤ 2 * notNormalThreeCountCore output leaf +
            GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) empty
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have exponentBound : KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
      a * (u : ℝ) ≤ nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ)) := by
    have gNonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h1 : KB * (omitted.card : ℝ) ≤ KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left omittedCount KBNonnegative
    have h2 : a * (u : ℝ) ≤ a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left terminalCountReal aNonnegative
    have h3 : KB * (ρ : ℝ) ≤ KB * ((g : ℝ) + (ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) KBNonnegative
    calc
      KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) =
          KB * (ρ : ℝ) + KB * (omitted.card : ℝ) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) := by
        ring
      _ ≤ KB * ((g : ℝ) + (ρ : ℝ)) + KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) +
          Ks * ((g : ℝ) + (ρ : ℝ)) + a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        linarith
      _ = nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ)) := by
        simp only [nineEightyOneLogExponent, ← KBDef, ← aDef, ← KsDef]
        ring
  -- Assembly of the four factors.
  have clockNonnegative : 0 ≤ (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
      (Real.rpow_nonneg LPositive.le _)
  have sectorNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e :=
    mul_nonneg (mul_nonneg AbNonnegative (Real.rpow_nonneg LPositive.le _))
      epsilonPowerNonnegative
  have radiusNonnegative : 0 ≤ c₃ ^ m * L ^ (a * (u : ℝ)) * P :=
    mul_nonneg (mul_nonneg (pow_nonneg c₃Nonnegative m) (Real.rpow_nonneg LPositive.le _))
      PNonnegative
  have sectorLe : Csec leaf ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) := by
    exact sectorConstant leaf
  calc
    ENNReal.ofReal B * Csec leaf * ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau omitted) *
        (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
          HardSphere.collisionSphereMeasure d)) Set.univ =
        (ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau omitted)) * Csec leaf *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
          (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
            HardSphere.collisionSphereMeasure d)) Set.univ := by
      ring
    _ ≤ ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)))) *
          ENNReal.ofReal (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * ENNReal.ofReal (σ' ^ m) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' clock sectorLe) le_rfl) sphere
    _ = ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
          (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg clockNonnegative sectorNonnegative)
          radiusNonnegative),
        ENNReal.ofReal_mul (mul_nonneg clockNonnegative sectorNonnegative),
        ENNReal.ofReal_mul clockNonnegative]
    _ ≤ ENNReal.ofReal (L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
          ((ρ : ℝ) + (g : ℝ))) * p.epsilon ^ e *
          (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P) := by
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) = L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * L ^ (a * (u : ℝ)) := by
        rw [Real.rpow_add LPositive, Real.rpow_add LPositive]
      have constantSplit : (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m =
          (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m := by
        simp only [nineEightyOneConstant, ← ccDef, ← c₃Def, ← σDef]
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      have monotone : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) ≤ L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ *
            ((ρ : ℝ) + (g : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le logOne exponentBound
      have constantNonnegative : 0 ≤ (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
          AbNonnegative) (pow_nonneg c₃Nonnegative m)) (pow_nonneg (zero_le_one.trans σOne) m)
      calc
        (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
            (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m =
            L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
              a * (u : ℝ)) * p.epsilon ^ e *
              ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          rw [split]
          ring
        _ ≤ L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          apply mul_le_mul_of_nonneg_right _ PNonnegative
          apply mul_le_mul_of_nonneg_right _ constantNonnegative
          exact mul_le_mul_of_nonneg_right monotone epsilonPowerNonnegative
        _ = L ^ (nineEightyOneLogExponent d layers C954 Cv K₁ * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P := by
          rw [constantSplit]


end PerLeaf

/-! ## The link-weighted input of the final Section 9.2 assembly -/

section Inputs

open Section92ActualNinePointTwoAssembly Section92ActualLeafCountsB
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The link-weighted event-fold input: the weighted node and terminal transfers with their
(9.78) costs**, the weighted form of `NodeTerminalTransfersInput`: per leaf a link
assignment, ONE node cost function and ONE terminal cost (for all lattice labels, choices,
orientations, schedules and angles), the node transfers running from the assignment's weight
at `n` to its weight at `n + 1`, the terminal transfer integrating its terminal factor; the
unit-node, loss-node and terminal bounds as in `NodeTerminalTransfersInput`. Its original
docstring: the node and terminal transfers with their (9.78)
costs** (the classification dispatch and the terminal workers), in exactly the shape that
`exists_actual_word_981_capped_per_leafB` consumes. For the solution's weight `β` and bound
`Bq`, the layer count and the velocity cap `Cv ≥ 1`, the loss constants `c₁ ≥ 1`, `K₁ ≥ 0` are
fixed before the payment width; for every payment width a threshold; then for every actual
member source on the relaxed-link chart with the physical width and density, `1 ≤ ρ`, every
output core with `noTwo` and (9.23) on its goodness restriction, and the solution data, a fold
parameter `γ' ≤ β / 10` and, per leaf, ONE node cost function and ONE terminal cost (for all
lattice labels, choices, orientations, schedules and angles) with the node transfers, the
terminal transfer, the unit-node bound, the weighted loss-node bound and the weighted terminal
bound of the (9.78) form. -/
def WeightedNodeTerminalTransfersInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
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
            LinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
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
                cost leaf n ≤ 1) ∧
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n)) ∧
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
                  emptyEndFactorCore output leaf e))

/-- **The capped (9.81) per-leaf bound from the link-weighted node and terminal transfers**:
the proof of `cappedLeafSumInput_of_transfers` with `exists_actual_word_981_capped_per_leaf_weightedB`.
Its original docstring: the capped per-leaf bound from the node and terminal transfers (the
unweighted event fold): `exists_actual_word_981_capped_per_leafB` at the clock parameter
`γ = min 1 (β/40)`, with `C₀ = nineEightyOneConstant d Γ γ Bq` and
`K₀ = nineEightyOneLogExponent d L C954 Cv K₁`; its threshold also contains `e^{-c₁}` and
`e^{-(Bq+1)}` (so `c₁ ≤ |log ε|` and `Bq + 1 ≤ |log ε|`). The counting hypotheses are proved:
`unselectedSourceAtomsCountB`, `unselectedTerminalsCountB` and `source_lineCount_le_leaf`. -/
theorem cappedLeafSumInput_of_weightedTransfers (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : WeightedNodeTerminalTransfersInput d Gamma hd) : CappedLeafSumInput d Gamma hd := by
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
  refine ⟨nineEightyOneLogExponent d layers C954 Cv K₁,
    nineEightyOneLogExponent_nonneg d layers C954 K₁Nonnegative, ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ := exists_actual_word_981_capped_per_leaf_weightedB
    layers Gamma Delta Cv beta gamma hd betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-c₁)) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule X one
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-c₁) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, links, cost, t, transfer, terminal, unitNodes, lossNodes,
    terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT logSmall tauRange two f0
      finite source constants input capLayer member tau_same density_same rhoOne output noTwo
      separated q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  exact perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative
    logLarge BqLog links cost t transfer terminal unitNodes lossNodes terminalBound count954
    (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf) schedule X one

end Inputs

end

end Boltzmann.Estimates.Section92ActualLinkWeightedSectorB
