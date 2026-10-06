module

public import Boltzmann.Estimates.Section92ActualLinkDispatchB
public import Boltzmann.Estimates.Section92ActualLinkTerminalLinksB

/-!
# The per-leaf link route: the node dispatch and the terminal links

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78)–(9.79) and the remark before (9.78) (printed pp. 88–89); Definition
9.4(3a), (3e), (3f) (pp. 83–84); Propositions 9.1–9.3 (pp. 75–83).

`weighted_leaf_link_routeB` puts together, for one leaf and one valid link
assignment `a` whose terminal links are read on empty ends of the terminal
remainder and terminal-piece edges:

* the link-weighted node dispatch (`linkEventCostB_fold_dispatchB`): the node
  transfers from `a.weight n` to `a.weight (n + 1)` with cost
  `linkEventCostB … n` at the fold parameter `γ = γ₀ |log ε|^(-2 Cv)`, the unit
  bound and the loss bound;
* the terminal with terminal links
  (`exists_weighted_terminal_link_transfer_and_boundB`): one cost `t` with the
  weighted terminal transfer from `a.weight N` with the terminal factor of
  `a`, and `TerminalBoundB`.

These are, for one leaf, the five conjuncts that
`WeightedNodeTerminalTransfersInput` (`Section92ActualLinkWeightedSectorB`)
asks at every leaf, for every `c₁ ≥ max 2 (2 · eventLossConstantB)` and
`K₁ ≥ max 0 (max eventLossExponentB terminalLogExponent)`.

`assignmentWithTerminalLinksB_valid`: replacing the terminal links of a valid
assignment (e.g. the canonical one, `canonicalLinkAssignmentB_valid`) keeps
it valid.

## Nonclaims

The named inputs of the node dispatch (the uniform transfers of the
non-link classes and the two port/slot premises of the links), the terminal
certificate, the terminal reading, the disjointness of the terminal links
from the node links and the once-gain count `paid` are hypotheses here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkLeafRouteB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalNodeStepsB
open Section92ActualEventFoldB Section92ActualEventTransfersB Section92ActualEventDispatchB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalEventTransferB Section92ActualWordComponentFactorB
open Section92ActualPerLeafRateB Section92ActualThirtyThreeBNodeMassB
open Section92ThirtyThreeBLeafKernelMass
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open scoped ENNReal

noncomputable section

/-! ## Replacing the terminal links keeps validity -/

section Valid

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Replacing the terminal links of a valid assignment keeps it valid**:
validity only reads the node links and their nodes. -/
theorem assignmentWithTerminalLinksB_valid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (a : LinkAssignmentB output leaf select)
    (terminal : Finset source.molecule.data.incidence.Link)
    (disjoint : Disjoint a.nodeLinks terminal) (valid : LinkAssignmentValidB output leaf select a) :
    LinkAssignmentValidB output leaf select (assignmentWithTerminalLinksB a terminal disjoint) :=
  ⟨valid.atLinkNodes, valid.covers⟩

end Valid

/-! ## The per-leaf route -/

section Route

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The per-leaf link route.** For one leaf, the link-weighted node dispatch
of a valid assignment `a` and the terminal with the terminal links of `a`
(read on empty ends of `R_N` and terminal-piece edges, with every good empty
end paid by an initial-gain mark or a terminal link): at the fold parameter
`γ = γ₀ |log ε|^(-2 Cv)` and the node cost `linkEventCostB …`, one terminal cost
`t` such that the node transfers, the terminal transfer from the weight
`a.weight N` with the terminal factor of `a`, the unit bound, and for every
`c₁ ≥ max 2 (2 · eventLossConstantB)` and `K₁ ≥ max 0 (max eventLossExponentB
terminalLogExponent)` the loss bound and `TerminalBoundB` hold: the five
per-leaf conjuncts of `WeightedNodeTerminalTransfersInput`. -/
theorem weighted_leaf_link_routeB {hd : 2 ≤ d}
    {two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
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
    (CxNonnegative : 0 ≤ Cx)
    (logOne : 1 ≤ |Real.log p.epsilon|) (smallQuarter : p.epsilon ≤ 1 / 4)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau)
    (smallNonserial : p.epsilon ≤ MixedFixedRootComposition.ThirtyThreeB.nonserialThreshold d)
    (smallTerminal : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (thirtyThreeA : ThirtyThreeAUniformTransfersB p hd two f0 finite output leaf select noTwo beta
      Bq (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv)
    (goodThreeOther : GoodThreeOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv)
    (goodFourOther : GoodFourOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (fortyFour : FortyFourUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (externalSlots : ThreeExternalSlotsB p output leaf select noTwo)
    (fourNear : FourLinkNearTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (certificate : TerminalBlockCertificateB output leaf select noTwo)
    (a : LinkAssignmentB output leaf select) (valid : LinkAssignmentValidB output leaf select a)
    (reading : TerminalLinkReadingB output leaf select noTwo a)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (a.terminalLinks.image reading.emptyEdge).card) :
    let gamma := gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))
    let cost := linkEventCostB p output leaf select noTwo gamma Cv
      (p.epsilon ^ RawIncidence.upsilon d * |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv)
      Cx
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
        PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n)
          (a.weight (n + 1)) n more (cost n)) ∧
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv
          (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
          a.terminalFactor t) ∧
      (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        ¬ PrefixNodeNonUnitB output leaf select n → cost n ≤ 1) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) ≤ c₁ → 0 ≤ K₁ →
        eventLossExponentB d Cv Cx ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
          PrefixNodeNonUnitB output leaf select n →
            ENNReal.ofReal (prefixGainWeightB output leaf select n) * cost n ≤
              ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                ENNReal.ofReal (prefixBlockFactorB output leaf select n)) ∧
        TerminalBoundB output leaf select c₁ K₁ t := by
  intro gamma cost
  have positive := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 := smallQuarter.trans (by norm_num)
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have gammaNonnegative : 0 ≤ gamma :=
    (mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)).le
  have smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg
      ((fourThreshold_le_goodFourThreshold d input.tau).trans (le_max_left _ _))))
  obtain ⟨-, transfers, unit, loss⟩ := linkEventCostB_fold_dispatchB p output leaf select noTwo
    tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound gamma0
    gamma0Positive Cv Cx CvNonneg logOne smallQuarter separated smallLeaf smallNonserial smallFour
    radiusBound thirtyThreeA goodThreeOther goodFourOther fortyFour externalSlots fourNear a valid
  obtain ⟨t, terminal, bound⟩ := exists_weighted_terminal_link_transfer_and_boundB p hd two f0
    finite output leaf select noTwo tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound Cv Cx CxNonnegative radiusBound smallTerminal
    certificate a reading paid
  refine ⟨t, transfers, fun alpha choices orientations schedule theta =>
    terminal alpha choices orientations schedule theta _
      (fun original => a.weight_le_one positive epsilonOne _ original), unit,
    fun c₁ K₁ two_le_c₁ lossConstant K₁Nonnegative lossExponent terminalExponent =>
      ⟨loss c₁ K₁ lossConstant lossExponent,
        bound c₁ K₁ two_le_c₁ K₁Nonnegative terminalExponent⟩⟩

end Route

end

end Boltzmann.Estimates.Section92ActualLinkLeafRouteB
