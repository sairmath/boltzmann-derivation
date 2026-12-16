module

public import Boltzmann.Estimates.Section92ActualLinkUniformInputsB
public import Boltzmann.Estimates.Section92ActualLinkTerminalFourB
public import Boltzmann.Estimates.Section92ActualLinkWeightedSectorB
public import Boltzmann.Estimates.Section92ActualTerminalFourCertificateB
public import Boltzmann.Estimates.Section92Eq954InputsB
public import Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius

/-!
# The link route of Section 9.2 assembled: the per-leaf sector input and Theorem 1

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78)–(9.79) and the remark before (9.78) (printed pp. 88–89); Definition 9.4
(pp. 83–84); Propositions 9.1–9.3 (pp. 75–83); (9.81) and (9.54) (pp. 85–90).

The link-weighted per-leaf input `WeightedNodeTerminalTransfersInput`
(`Section92ActualLinkWeightedSectorB`) is assembled leaf by leaf:

* `weighted_leaf_canonical_link_routeB`: the per-leaf route of
  `weighted_leaf_link_routeB` for the canonical assignment with terminal links
  (`canonicalTerminalAssignmentB`), with the node inputs DERIVED
  (`Section92ActualLinkUniformInputsB`: the `{33A}`, non-link good `{3}`,
  non-link good `{4}` uniform transfers, the `{3}` external chart slots, the
  `{4}` link near transfers) and the terminal of the canonical reading
  (`exists_weighted_terminal_canonical_transfer_and_boundB`).
* The numerical thresholds are fixed before the source: the tube threshold at
  `max 1 L` (`tubeThreshold_antitoneB`, `prefixClockHorizonB_le_layersB`, the
  source's top layer is at most `L`), the `{33B}` leaf-kernel and terminal
  thresholds at the payment width `Δ` (`leafKernelMassEpsilonThreshold_antitoneB`,
  `terminalThreshold_monoB`), the loss constant at width `1`
  (`eventLossConstantB_monoB`), the radius bound from
  `exists_uniform_original_plus_log_tube_radius` with
  `Cx = originalPlusLogTubeExponent d L Cv`, the fold parameter
  `γ = (β/10) |log ε|^(-2 Cv)`.
* `LinkRouteLeafInputsB`, `LinkRouteNamedInputsB`: **the named inputs left
  open**, collected in one structure per leaf: (i) the `{44}` node transfers
  `FortyFourUniformTransfersB` and the terminal certificate of a first `{44}`
  (Definition 9.4(3d) does not give the `{44}` shape certificate); (ii) the
  link accounting: the terminal certificate of a first `{4}` that is good only
  through an initial link, `LinkReadOnceB`, and the once-gain count of the
  empty ends at the terminal (in the shape `goodEmptyCount ≤ #onEmpty +
  #(linked empty ends of R_N)`; `terminal_paid_of_linkedB` derives it when every
  good unmarked empty end is linked to an edge of the terminal piece).
* `weightedNodeTerminalTransfersInput_of_linkRouteB`,
  `cappedLeafSumInput_of_linkRouteB`, `ninePointTwoPerLeafInputsBounded_of_linkRouteB`
  and `theoremOneClassicalExplicitRateStatement_of_linkRouteB`: Theorem 1 from
  these named inputs and the two named producers (covered Through, P6.3).

## Nonclaims

The named inputs of `LinkRouteNamedInputsB` are not produced here. Their
once-gain count of the empty ends fails for a leaf whose target has an
atom-free initial-link tree (`k` empty ends, `k - 1` links, all `k` good by
Definition 9.4(3f)), so the Theorem 1 route of this module is conditional on a
premise that is false in general. The live route is the deficit ledger
(`Section92ActualLinkDeficitInputB`, `Section92ActualNinePointTwoDeficitBridge`),
which reuses the threshold lemmas of this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkInputsB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB nonserialThreshold nonserialThreshold_pos)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalNodeStepsB
open Section92ActualEventFoldB Section92ActualEventTransfersB Section92ActualEventDispatchB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalEventTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualThirtyThreeBNodeMassB Section92ThirtyThreeBLeafKernelMass
open Section92ActualThirtyThreeATubeVolume Section92ActualPrefixClockSupportB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open Section92ActualLinkUniformInputsB Section92ActualLinkTerminalReadingB
open Section92ActualLinkReadOnceB
open Section92ActualLinkTerminalFourB
open Section92ActualLinkWeightedSectorB Section92ActualTerminalFourCertificateB
open Section92ActualNinePointTwoAssembly Section92Eq954InputsB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal

noncomputable section

/-! ## The numerical thresholds, fixed before the source -/

section Thresholds

/-- The constant of the `{33A}` tube estimate is monotone in the clock bound. -/
theorem tubeBaseConstant_monoB (d : ℕ) {T T' : ℝ} (hT : 0 ≤ T) (le : T ≤ T') :
    tubeBaseConstant d T ≤ tubeBaseConstant d T' := by
  have hsigma := sphereMass_nonneg d
  have hT' : 0 ≤ T' := hT.trans le
  unfold tubeBaseConstant
  gcongr

/-- **The tube threshold decreases with the clock bound.** -/
theorem tubeThreshold_antitoneB (d : ℕ) {T T' : ℝ} (hT : 0 ≤ T) (le : T ≤ T') :
    tubeThreshold d T' ≤ tubeThreshold d T := by
  unfold tubeThreshold tubeLogConstant
  gcongr
  exact tubeBaseConstant_monoB d hT le

/-- **The `{33B}` leaf-kernel threshold decreases with the layer width.** -/
theorem leafKernelMassEpsilonThreshold_antitoneB (d : ℕ) (hd : 2 ≤ d)
    {tau tau' : PositiveLayerWidth} (le : (tau.1 : ℝ) ≤ (tau'.1 : ℝ)) :
    leafKernelMassEpsilonThreshold d hd tau' ≤ leafKernelMassEpsilonThreshold d hd tau := by
  have nonneg : (0 : ℝ) ≤ (tau.1 : ℝ) := NNReal.coe_nonneg _
  dsimp only [leafKernelMassEpsilonThreshold]
  gcongr

/-- **The terminal threshold increases with the layer width.** -/
theorem terminalThreshold_monoB (d : ℕ) {tau tau' : PositiveLayerWidth}
    (le : (tau.1 : ℝ) ≤ (tau'.1 : ℝ)) :
    terminalThreshold d tau ≤ terminalThreshold d tau' := by
  have nonneg : (0 : ℝ) ≤ (tau.1 : ℝ) := NNReal.coe_nonneg _
  have sigma : 0 ≤ (HardSphere.collisionSphereMeasure d Set.univ).toReal := ENNReal.toReal_nonneg
  have c : 0 ≤ (Estimates.euclideanBallVolumeConstant d).toReal := ENNReal.toReal_nonneg
  dsimp only [terminalThreshold, goodFourThreshold, goodFortyFourThreshold,
    ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant]
  gcongr

/-- **The loss constant of the event costs increases with the layer width.** -/
theorem eventLossConstantB_monoB (d : ℕ) {gamma0 tau tau' : ℝ} (gamma0Positive : 0 < gamma0)
    (le : tau ≤ tau') :
    eventLossConstantB d gamma0 tau ≤ eventLossConstantB d gamma0 tau' := by
  have L := localizationConstantB_nonneg d gamma0Positive
  have C := goodThreeConstant_nonnegB d
  unfold eventLossConstantB
  gcongr

/-- The top layer of an actual member source is at most the layer count. -/
theorem ellHi_le_of_memberB (p : Proposition325Parameters)
    (capLayer : PositiveCumulantLayerIndex p.L) (source : InitialGainMolecule)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) :
    source.molecule.data.layers.bounds.ellHi ≤ p.L := by
  have same : source.molecule.data.layers.bounds.ellHi = capLayer.1 := by
    rcases member with regular | error
    · exact regular.2.1
    · exact error.1.2.1
  rw [same]
  exact (Finset.mem_Icc.mp capLayer.2).2

/-- The clock bound of the prefix is at most `max 1 L` at a width at most one. -/
theorem prefixClockHorizonB_le_layersB (source : InitialGainMolecule) (tau : PositiveLayerWidth)
    {layers : ℕ} (ellHiLe : source.molecule.data.layers.bounds.ellHi ≤ layers)
    (tauOne : (tau.1 : ℝ) ≤ 1) :
    prefixClockHorizonB source tau ≤ max 1 (layers : ℝ) := by
  unfold prefixClockHorizonB
  have maxLe : max 1 (source.molecule.data.layers.bounds.ellHi : ℝ) ≤ max 1 (layers : ℝ) :=
    max_le_max le_rfl (by exact_mod_cast ellHiLe)
  calc max 1 (source.molecule.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤
        max 1 (source.molecule.data.layers.bounds.ellHi : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left tauOne (zero_le_one.trans (le_max_left _ _))
    _ = max 1 (source.molecule.data.layers.bounds.ellHi : ℝ) := mul_one _
    _ ≤ max 1 (layers : ℝ) := maxLe

end Thresholds

/-! ## The per-leaf route of the canonical assignment -/

section Route

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The per-leaf link route of the canonical assignment with terminal links.**
At the fold parameter `γ = γ₀ |log ε|^(-2 Cv)` and the node cost
`linkEventCostB …`, one terminal cost `t` with the five per-leaf conjuncts of
`WeightedNodeTerminalTransfersInput` for the assignment
`canonicalTerminalAssignmentB` (the node transfers, the terminal transfer from
the terminal weight with the terminal factor, the unit bound, and for every
`c₁ ≥ max 2 (2 · eventLossConstantB)` and `K₁ ≥ max 0 (max eventLossExponentB
terminalLogExponent)` the loss bound and `TerminalBoundB`). The node inputs of
the link-weighted dispatch are derived; the remaining inputs are the `{44}`
transfers, the terminal certificate, `LinkReadOnceB` and the once-gain count
`paid` of the terminal. -/
theorem weighted_leaf_canonical_link_routeB {hd : 2 ≤ d}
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
    (smallNonserial : p.epsilon ≤ nonserialThreshold d)
    (smallTerminal : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (fortyFour : FortyFourUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (fortyFourFirst : ∀ X : (output.word.target leaf.1).incidence.CutComponent,
      (outputMolecule output.word leaf)[0]? = some X → X.IsFortyFour →
      TerminalBlockCertificateB output leaf select noTwo)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
        PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest
          alpha Cv ((extendedTerminalAssignmentB output leaf select noTwo).weight n)
          ((extendedTerminalAssignmentB output leaf select noTwo).weight (n + 1)) n more
          (linkEventCostB p output leaf select noTwo (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)))
            Cv (p.epsilon ^ RawIncidence.upsilon d *
              |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) Cx n)) ∧
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell
          before highest alpha Cv
          ((extendedTerminalAssignmentB output leaf select noTwo).weight
            ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
          (extendedTerminalAssignmentB output leaf select noTwo).terminalFactor t) ∧
      (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        ¬ PrefixNodeNonUnitB output leaf select n →
          linkEventCostB p output leaf select noTwo (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)))
            Cv (p.epsilon ^ RawIncidence.upsilon d *
              |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) Cx n ≤ 1) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) ≤ c₁ → 0 ≤ K₁ →
        eventLossExponentB d Cv Cx ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
          PrefixNodeNonUnitB output leaf select n →
            ENNReal.ofReal (prefixGainWeightB output leaf select n) *
                linkEventCostB p output leaf select noTwo
                  (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) Cv
                  (p.epsilon ^ RawIncidence.upsilon d *
                    |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) Cx n ≤
              ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                ENNReal.ofReal (prefixBlockFactorB output leaf select n)) ∧
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 := smallQuarter.trans (by norm_num)
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have gammaPositive : 0 < gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)) :=
    mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)
  have smallGoodFour : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)) :=
    smallTerminal.trans (Real.exp_le_exp.mpr (neg_le_neg
      ((fourThreshold_le_goodFourThreshold d input.tau).trans (le_max_left _ _))))
  obtain ⟨-, transfers, unit, loss⟩ := linkEventCostB_fold_dispatchB p output leaf select noTwo
    tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound gamma0
    gamma0Positive Cv Cx CvNonneg logOne smallQuarter separated smallLeaf smallNonserial smallFour
    radiusBound
    (thirtyThreeAUniformTransfersB_derived p hd two f0 finite output leaf select noTwo tau_same beta
      betaPositive _ gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound Cv
      smallTube)
    (goodThreeOtherUniformTransfersB_derived p hd two f0 finite output leaf select noTwo tau_same
      beta betaPositive _ gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound
      Cv CvNonneg smallQuarter)
    (goodFourOtherUniformTransfersB_derived p hd two f0 finite output leaf select noTwo tau_same
      beta betaPositive _ gammaPositive.le q ell before highest T horizon Bq BqNonnegative
      solutionBound Cv Cx smallGoodFour radiusBound)
    fortyFour (threeExternalSlotsB_derived p output leaf select noTwo)
    (fourLinkNearTransfersB_derived p hd two f0 finite output leaf select noTwo tau_same beta
      betaPositive _ gammaPositive.le q ell before highest T horizon Bq BqNonnegative solutionBound
      Cv Cx smallGoodFour radiusBound)
    (extendedTerminalAssignmentB output leaf select noTwo)
    (extendedTerminalAssignmentB_valid output leaf select noTwo (linkReadOnceB output leaf select))
  obtain ⟨t, terminal, bound⟩ := exists_weighted_terminal_extended_transfer_and_boundB p hd two f0
    finite output leaf select noTwo tau_same beta betaPositive _ gammaPositive.le q ell before
    highest T horizon Bq BqNonnegative solutionBound Cv Cx CxNonnegative radiusBound smallTerminal
    fortyFourFirst paid
  refine ⟨t, transfers, fun alpha choices orientations schedule theta =>
    terminal alpha choices orientations schedule theta _
      (fun original => (extendedTerminalAssignmentB output leaf select noTwo).weight_le_one positive
        epsilonOne _ original), unit,
    fun c₁ K₁ two_le_c₁ lossConstant K₁Nonnegative lossExponent terminalExponent =>
      ⟨loss c₁ K₁ lossConstant lossExponent,
        bound c₁ K₁ two_le_c₁ K₁Nonnegative terminalExponent⟩⟩

end Route

/-! ## The named inputs left open, and the assembly -/

section Inputs

/-- **The named inputs left open on the link route, at one leaf** (one
structure; all at the Definition 9.4 selection `normalThreeSelectCore`):

* (i) `fortyFour`: the `{44}` node transfers `FortyFourUniformTransfersB` at
  every fold parameter `γ > 0` and every position exponent `Cx` with the radius
  bound; `fortyFourFirst`: the terminal certificate of a first `{44}` run
  component. Definition 9.4(3d) does not give the `{44}` shape certificate
  (its regularity after fixing).
* (ii) the link accounting: `paid`, the once-gain count of the empty ends at
  the terminal: every good empty end is paid by an initial-gain mark or by an empty end of `R_N` read by
  a terminal link (the premise `paid` of the terminal with terminal links;
  `terminal_paid_of_linkedB` derives it when every good unmarked empty end is
  initially linked to an edge of the terminal piece, so it can only fail for an
  empty end linked to an edge peeled earlier or to another empty end). -/
structure LinkRouteLeafInputsB {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {source : InitialGainMolecule} {constants : Constants}
    {input : QualifiedSourceInput source .regular d p.epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv : ℝ) : Prop where
  /-- (i) The `{44}` node transfers. -/
  fortyFour : ∀ (gamma : ℝ), 0 < gamma → ∀ (Cx : ℝ),
    (∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) →
    FortyFourUniformTransfersB p hd two f0 finite output leaf (normalThreeSelectCore output leaf)
      noTwo beta Bq gamma q ell before highest Cv Cx
  /-- (i) The terminal certificate of a first `{44}`. -/
  fortyFourFirst : ∀ X : (output.word.target leaf.1).incidence.CutComponent,
    (outputMolecule output.word leaf)[0]? = some X → X.IsFortyFour →
    TerminalBlockCertificateB output leaf (normalThreeSelectCore output leaf) noTwo
  /-- (ii) The once-gain count of the empty ends at the terminal. -/
  paid : goodEmptyCount input output.word leaf ≤
    (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
      (Finset.univ.image
        (terminalLinkEmptyEdgeB output leaf (normalThreeSelectCore output leaf) noTwo)).card

/-- **The named inputs of the link route**: for the solution's weight `β` and
bound `Bq`, the layer count and the velocity cap `Cv ≥ 1`, every payment width
`Δ < 1`, a threshold, below which, at every actual member source on the
relaxed-link chart with the physical width and density, `1 ≤ ρ`, every output
core with `noTwo` and (9.23) on its goodness restriction, the solution data and
`ε ≤ exp (-terminalThreshold d τ)`, every leaf carries `LinkRouteLeafInputsB`.
These are the hypotheses under which `WeightedNodeTerminalTransfersInput`
consumes them. -/
def LinkRouteNamedInputsB (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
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
      p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)) →
    ∀ leaf : Leaf output.word,
      LinkRouteLeafInputsB p hd two f0 finite output leaf noTwo beta Bq q ell before highest Cv

/-- **The link-weighted per-leaf input from the named inputs of the link
route.** The fold parameter is `γ = (β/10) |log ε|^(-2 Cv)`, the position
exponent `Cx = originalPlusLogTubeExponent d L Cv`, the loss constants
`c₁ = max 2 (2 · eventLossConstantB d (β/10) 1)` and
`K₁ = max 0 (max eventLossExponentB terminalLogExponent)` (fixed before the
payment width); per leaf the canonical assignment with terminal links, the
node cost `linkEventCostB …` and the terminal cost of
`weighted_leaf_canonical_link_routeB`. -/
theorem weightedNodeTerminalTransfersInput_of_linkRouteB (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : LinkRouteNamedInputsB d Gamma hd) : WeightedNodeTerminalTransfersInput d Gamma hd := by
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
    Section92ActualOriginalPlusLogTubeRadius.exists_uniform_original_plus_log_tube_radius d layers
      Gamma (layers : ℝ) Cv (by omega)
  refine ⟨min epsilonN (min epsilonR (min (1 / 4) (min (tubeThreshold d (max 1 (layers : ℝ)))
      (min (leafKernelMassEpsilonThreshold d hd Delta) (min (nonserialThreshold d)
        (Real.exp (-(terminalThreshold d Delta)))))))),
    lt_min positiveN (lt_min positiveR (lt_min (by norm_num) (lt_min (Real.exp_pos _)
      (lt_min (leafKernelMassEpsilonThreshold_pos d hd Delta) (lt_min (nonserialThreshold_pos d)
        (Real.exp_pos _)))))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated q ell before highest
    T horizon solutionBound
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
    exact ellHi_le_of_memberB p capLayer source member
  have smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau) :=
    smallTube₀.trans (tubeThreshold_antitoneB d (prefixClockHorizonB_nonneg source input.tau)
      (prefixClockHorizonB_le_layersB source input.tau ellHiLe tauOne))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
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
    exact radius p dimensionEq layersEq GammaEq smallR finalTime capLayer source member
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
  -- the named inputs and the route at every leaf
  have leafInputs := named p dimensionEq layersEq GammaEq smallN logSmall tauRange two f0 finite
    source constants input capLayer member tau_same density_same rhoOne output noTwo separated q
    ell before highest T horizon solutionBound smallTerminal
  have route := fun leaf : Leaf output.word =>
    weighted_leaf_canonical_link_routeB p output leaf (normalThreeSelectCore output leaf) noTwo
      tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound
      (beta / 10) gamma0Positive Cv Cx CvNonneg CxNonneg logOne smallQuarter separated smallLeaf
      smallNonserial smallTerminal smallTube radiusBound
      ((leafInputs leaf).fortyFour _ gammaPositive Cx radiusBound)
      (leafInputs leaf).fortyFourFirst (leafInputs leaf).paid
  choose t transfers terminal unit bounds using route
  exact ⟨beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv)), gammaUpper,
    fun leaf => extendedTerminalAssignmentB output leaf (normalThreeSelectCore output leaf) noTwo,
    fun leaf => linkEventCostB p output leaf (normalThreeSelectCore output leaf) noTwo
      (beta / 10 * |Real.log p.epsilon| ^ (-(2 * Cv))) Cv
      (p.epsilon ^ RawIncidence.upsilon d * |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv)
      Cx,
    t, transfers, terminal, unit,
    fun leaf => (bounds leaf c₁ K₁ (le_max_left _ _) lossConstant K₁Nonnegative lossExponent
      terminalExponent).1,
    fun leaf => (bounds leaf c₁ K₁ (le_max_left _ _) lossConstant K₁Nonnegative lossExponent
      terminalExponent).2⟩

/-- **The capped (9.81) per-leaf sector input from the named inputs of the link
route.** -/
theorem cappedLeafSumInput_of_linkRouteB (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : LinkRouteNamedInputsB d Gamma hd) : CappedLeafSumInput d Gamma hd :=
  cappedLeafSumInput_of_weightedTransfers d Gamma hd
    (weightedNodeTerminalTransfersInput_of_linkRouteB d Gamma hd inputs)

/-- **The per-leaf inputs of the bounded Section 9.2 head from the named inputs
of the link route** (the (9.54) fields are proved, `Section92Eq954InputsB`). -/
theorem ninePointTwoPerLeafInputsBounded_of_linkRouteB (d Gamma : ℕ) (hd : 2 ≤ d)
    (inputs : LinkRouteNamedInputsB d Gamma hd) : NinePointTwoPerLeafInputsBounded d Gamma hd :=
  ninePointTwoPerLeafInputsBounded_of_sector (cappedLeafSumInput_of_linkRouteB d Gamma hd inputs)

/-- **Theorem 1 from the named inputs of the link route and the two other named
producers** (the covered Through producer and Proposition 6.3). -/
theorem theoremOneClassicalExplicitRateStatement_of_linkRouteB
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (inputs : LinkRouteNamedInputsB d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers.NamedActualCoveredThroughProducer
        d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers.NamedProposition63Producer
        d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_ninePointTwoInputs d Gamma hd positiveGamma
    (ninePointTwoPerLeafInputsBounded_of_linkRouteB d Gamma hd inputs) coveredThrough proposition63

end Inputs

end

end Boltzmann.Estimates.Section92ActualLinkInputsB
