module

public import Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalStatementB
public import Boltzmann.Estimates.Section92ActualLinkWitnessDeficitB

/-!
# The ledger route at incoming-witness choices: the deficit input for admissible outputs

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78)–(9.79) and the remark before (9.78) (printed pp. 88–89); Proposition
9.2(3) (p. 77); Definition 9.4(3d), (3e), (3f) (pp. 83–84); the per-leaf
(9.81) and the paragraph after it (p. 90).

The witness variant of the ledger route of `Section92ActualLinkLedgerTransfersB`.
Its one named terminal input is `MatchedEmptyTerminalBW`
(`Section92ActualMatchedEmptyTerminalStatementB`): the terminal integration of
the matched empty ends at incoming-witness choices, only at the ledger weight at
the terminal index. The deficit input it produces is
`LedgerDeficitWitnessTransfersInputW` (`Section92ActualLinkWitnessDeficitB`)
restricted to the output cores satisfying a per-output predicate `Admissible`
(alongside `ThirtyThreeBSeparatedOnRestrictionCore`):
`LedgerDeficitWitnessTransfersInputWS`.

## What is proved

* `weighted_terminal_matched_weight_transferBW`,
  `weighted_terminal_matched_event_transferBW`,
  `weighted_terminal_matched_pair_transferBW`: the three terminal case lemmas of
  the ledger route from `MatchedEmptyTerminalAtB` at the weight `H` itself.
* `exists_weighted_terminal_ledger_transfer_and_boundBW`: the terminal of the
  ledger route at witness choices with its (9.78) ledger bound, from
  `MatchedEmptyTerminalBW`.
* `ledgerDeficitWitnessTransfersInputWS_of_W`: the witness input implies its
  restriction to admissible outputs.
* `ledgerDeficitWitnessTransfersInputWS_of_matchedEmptyBW`: the restricted
  witness input from the named inputs `LedgerRouteNamedInputsBW` (only
  `MatchedEmptyTerminalBW` per leaf, for admissible outputs).
* `ledgerRouteNamedInputsBW_of_target`, `ledgerDeficitWitnessTransfersInputWS_of_target`:
  for the admissibility supplied by the cell symmetrization
  (`SymmetrizedAdmissibleB`: no O-born empty end, and the cell invariant under
  grafting the source empty-end coordinates), the terminal theorem
  `MatchedEmptyTerminalWTargetB` gives the named inputs, hence the restricted
  witness input.

## Nonclaims

`MatchedEmptyTerminalWTargetB` is not proved here, and no consumer of the
restricted witness input is given here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkLedgerWitnessB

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

noncomputable section

/-! ## The terminal case lemmas at one weight -/

section Matched

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted terminal transfer of a dominated terminal factor.** If the
lift of `G · H · T` is at most `ψ` (read on the terminal piece) times the lift
of `G · H · (matched links)`, then `MatchedEmptyTerminalAtB` (at `H`) gives the weighted
terminal transfer of `T` with cost `m · emptyEndMass ^ #ee · (2 ε^υ) ^ #matched`. -/
theorem weighted_terminal_matched_weight_transferBW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (matched : MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx alpha choices orientations schedule theta H)
    (ψ : Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence → ℝ≥0∞) (measurableψ : Measurable ψ)
    (m : ℝ) (mNonnegative : 0 ≤ m)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      ∫⁻ piece, ψ piece ∂actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon ≤
      ENNReal.ofReal m)
    (Tfactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (dominated : ∀ state,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (H original * Tfactor original)) 1 state ≤
        ψ (ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d state) *
          (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta q ell before highest
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
            (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
                (H original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
            1 state) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor
      (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) := by
  intro C inventory
  exact (mul_le_mul' le_rfl (lintegral_mono dominated)).trans
    (matched ψ measurableψ m mNonnegative mass C inventory)


/-- **The weighted terminal transfer of a piece event.** A measurable piece
event `E` of normalized mass at most `m` that carries the piece reading on the
support of the terminal lift (a terminal certificate, or a first `{44}`)
gives the weighted terminal transfer of the ledger assignment's terminal
factor, with cost `m · emptyEndMass ^ #ee · (2 ε^υ) ^ #matched`: the factors of
the links of a first `{4}` are at most one, and outside `E` the lift vanishes. -/
theorem weighted_terminal_matched_event_transferBW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (weightOne : ∀ original, H original ≤ 1)
    (matched : MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx alpha choices orientations schedule theta H)
    (small : p.epsilon ≤ 1)
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence))
    (measurablePiece : MeasurableSet Epiece) (m : ℝ) (mNonnegative : 0 ≤ m)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Epiece ≤
        ENNReal.ofReal m)
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Epiece) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (ledgerAssignmentB output leaf select).terminalFactor
      (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) := by
  have positive := p.epsilon_positive
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  refine weighted_terminal_matched_weight_transferBW p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv Cx H matched
    (Epiece.indicator 1) (measurable_one.indicator measurablePiece) m mNonnegative ?_
    (ledgerAssignmentB output leaf select).terminalFactor ?_
  · rw [lintegral_indicator_one measurablePiece]
    exact mass
  · intro state
    by_cases inside : ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d state ∈ Epiece
    · rw [Set.indicator_of_mem inside, Pi.one_apply, one_mul]
      exact packet.2.mono _ _ (fun _ original => mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (ledgerAssignmentB_terminalFactor_le_matched output leaf select positive small original)))
        1 state
    · rw [Set.indicator_of_notMem inside, zero_mul]
      by_contra nonzero
      have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
        (fun original => H original * (ledgerAssignmentB output leaf select).terminalFactor original)
        (fun original => (mul_le_mul' (weightOne original)
          ((ledgerAssignmentB output leaf select).terminalFactor_le_one positive small
            original)).trans_eq (one_mul 1))
        1 state (fun zero => nonzero (le_of_eq zero))
      exact inside (event 1 state plain)

/-- **The weighted terminal transfer of a first `{4}` good only through an
initial link.** The link `l₀` of the first `{4}` is read on two piece edges
`h₁`, `h₂`; its factor is the pair majorant on the piece, at most the near
indicator plus `ε^υ` on the box. With the box `E_box` carrying the piece
reading on the support (mass at most `m_box`) and the near event `E_near`
containing every state of `E_box` with `h₁`, `h₂` within `ε^(1-υ)` (mass at
most `m_near`), the ledger assignment's terminal factor transfers with cost
`(m_near + ε^υ m_box) · emptyEndMass ^ #ee · (2 ε^υ) ^ #matched`. -/
theorem weighted_terminal_matched_pair_transferBW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (Bq gamma : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (weightOne : ∀ original, H original ≤ 1)
    (matched : MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx alpha choices orientations schedule theta H)
    (small : p.epsilon ≤ 1)
    (Ebox Enear : Set (Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence))
    (measurableBox : MeasurableSet Ebox) (measurableNear : MeasurableSet Enear)
    (h₁ h₂ : (terminalPieceB output leaf select noTwo).incidence.Edge)
    (nearInside : ∀ x ∈ Ebox, dist (x.1 h₁).1 (x.1 h₂).1 ≤ RawIncidence.nearThreshold d p.epsilon →
      x ∈ Enear)
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Ebox)
    (mbox mnear : ℝ) (mboxNonnegative : 0 ≤ mbox) (mnearNonnegative : 0 ≤ mnear)
    (massBox : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Ebox ≤
        ENNReal.ofReal mbox)
    (massNear : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Enear ≤
        ENNReal.ofReal mnear)
    {l₀ : source.molecule.data.incidence.Link} (member : l₀ ∈ firstFourLinksB output leaf select)
    (pairRead : ∀ original, TargetRegularB output leaf original →
      linkFactorB output leaf l₀ original =
        edgeLinkMajorantB d p.epsilon (terminalPieceOriginalEdgeB output leaf select noTwo h₁)
          (terminalPieceOriginalEdgeB output leaf select noTwo h₂) original) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (ledgerAssignmentB output leaf select).terminalFactor
      (ENNReal.ofReal ((mnear + RawIncidence.farThreshold d p.epsilon * mbox) *
          emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) := by
  have positive := p.epsilon_positive
  let R := terminalRemainderB output leaf select noTwo
  have unaffected := terminal_unaffectedB output leaf select noTwo
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let matchedFactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞ := fun original =>
    ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original
  -- the pair majorant on the piece, and on the terminal remainder
  let ψ : Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence → ℝ≥0∞ :=
    Ebox.indicator (edgeLinkMajorantB d p.epsilon h₁ h₂)
  let πp : Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞ := fun state =>
    edgeLinkMajorantB d p.epsilon (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
      (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂) state
  have πpRead : ∀ state, πp state = edgeLinkMajorantB d p.epsilon h₁ h₂
      (ThirtyThreeB.leafReader R.data R.wf ∅ d state) := by
    intro state
    show edgeLinkMajorantB d p.epsilon (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
        (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂) state = _
    unfold edgeLinkMajorantB
    rw [isolated_piece_phaseB R.data R.wf ∅ unaffected state h₁,
      isolated_piece_phaseB R.data R.wf ∅ unaffected state h₂]
  have finiteπp : ∀ state, πp state ≠ ⊤ := fun state =>
    edgeLinkMajorantB_ne_top p.epsilon _ _ state
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon :=
    (farThreshold_pos positive).le
  refine weighted_terminal_matched_weight_transferBW p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv Cx H matched ψ
    ((measurable_edgeLinkMajorantB p.epsilon h₁ h₂).indicator measurableBox)
    (mnear + RawIncidence.farThreshold d p.epsilon * mbox)
    (add_nonneg mnearNonnegative (mul_nonneg farNonnegative mboxNonnegative)) ?_
    (ledgerAssignmentB output leaf select).terminalFactor ?_
  · -- the normalized mass of the pair majorant on the box
    have split : ∀ x, ψ x ≤ Enear.indicator 1 x +
        ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox.indicator 1 x := by
      intro x
      by_cases inside : x ∈ Ebox
      · show Ebox.indicator (edgeLinkMajorantB d p.epsilon h₁ h₂) x ≤ _
        rw [Set.indicator_of_mem inside, Set.indicator_of_mem inside, Pi.one_apply, mul_one]
        refine (edgeLinkMajorantB_le_near_add_far positive h₁ h₂ x).trans (add_le_add ?_ le_rfl)
        unfold edgeLinkNearB
        by_cases close : dist (x.1 h₁).1 (x.1 h₂).1 ∈
            Set.Iic (RawIncidence.nearThreshold d p.epsilon)
        · rw [Set.indicator_of_mem close, Set.indicator_of_mem (nearInside x inside close)]
          exact le_of_eq rfl
        · rw [Set.indicator_of_notMem close]
          exact bot_le
      · show Ebox.indicator (edgeLinkMajorantB d p.epsilon h₁ h₂) x ≤ _
        rw [Set.indicator_of_notMem inside]
        exact bot_le
    set μ := actualSource (terminalPieceB output leaf select noTwo)
      (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon with μDef
    set e := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (terminalPieceB output leaf select noTwo).incidence p.epsilon) with eDef
    calc e * ∫⁻ x, ψ x ∂μ
        ≤ e * ∫⁻ x, (Enear.indicator 1 x +
            ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox.indicator 1 x) ∂μ :=
          mul_le_mul' le_rfl (lintegral_mono split)
      _ = e * μ Enear + ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * (e * μ Ebox) := by
          rw [lintegral_add_left (measurable_one.indicator measurableNear),
            lintegral_const_mul _ (measurable_one.indicator measurableBox),
            lintegral_indicator_one measurableNear, lintegral_indicator_one measurableBox]
          ring
      _ ≤ ENNReal.ofReal mnear +
            ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * ENNReal.ofReal mbox :=
          add_le_add massNear (mul_le_mul' le_rfl massBox)
      _ = ENNReal.ofReal (mnear + RawIncidence.farThreshold d p.epsilon * mbox) := by
          rw [← ENNReal.ofReal_mul farNonnegative,
            ← ENNReal.ofReal_add mnearNonnegative (mul_nonneg farNonnegative mboxNonnegative)]
  · -- the domination of the terminal integrand
    intro state
    have upper : ∀ original, H original * (ledgerAssignmentB output leaf select).terminalFactor
        original ≤ H original * (matchedFactor original * linkFactorB output leaf l₀ original) :=
      fun original => mul_le_mul' le_rfl
        (ledgerAssignmentB_terminalFactor_le_link output leaf select positive small member original)
    have integrandEq : (fun (_ : ℝ≥0∞) original => G original *
          (H original * (matchedFactor original * linkFactorB output leaf l₀ original))) =
        (fun (_ : ℝ≥0∞) original => G original *
          (πp (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select)
            d original) * (H original * matchedFactor original))) := by
      funext b original
      refine speed_gaussian_mul_congr_of_regularB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest
        (fun o => H o * (matchedFactor o * linkFactorB output leaf l₀ o))
        (fun o => πp (actualBuildPrefixStateB output leaf select noTwo
          (terminalIndexB output leaf select) d o) * (H o * matchedFactor o))
        (fun o regular => ?_) original
      show H o * (matchedFactor o * linkFactorB output leaf l₀ o) =
        πp (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select)
          d o) * (H o * matchedFactor o)
      rw [pairRead o regular]
      have read := edgeLinkMajorantB_prefix_read p output leaf select noTwo
        (terminalIndexB output leaf select) p.epsilon
        (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
        (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂) o
      change edgeLinkMajorantB d p.epsilon (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
          (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂)
          (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select) d o) =
        edgeLinkMajorantB d p.epsilon (terminalPieceOriginalEdgeB output leaf select noTwo h₁)
          (terminalPieceOriginalEdgeB output leaf select noTwo h₂) o at read
      show H o * (matchedFactor o * edgeLinkMajorantB d p.epsilon
          (terminalPieceOriginalEdgeB output leaf select noTwo h₁)
          (terminalPieceOriginalEdgeB output leaf select noTwo h₂) o) =
        edgeLinkMajorantB d p.epsilon (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
          (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂)
          (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select) d o) *
          (H o * matchedFactor o)
      rw [read]
      ring
    have pulled : packet.1.lift (fun _ original => G original *
          (H original * (matchedFactor original * linkFactorB output leaf l₀ original))) 1 state =
        πp state * packet.1.lift (fun _ original => G original *
          (H original * matchedFactor original)) 1 state := by
      have rewritten := congrArg (fun F => packet.1.lift F 1 state) integrandEq
      exact rewritten.trans (actual_prefix_lift_pull_outB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select) πp finiteπp
        (fun _ original => H original * matchedFactor original) 1 state)
    by_cases zero : packet.1.lift (fun _ original => G original *
        (H original * (ledgerAssignmentB output leaf select).terminalFactor original)) 1 state = 0
    · rw [zero]
      exact bot_le
    · have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
        (fun original => H original * (ledgerAssignmentB output leaf select).terminalFactor original)
        (fun original => (mul_le_mul' (weightOne original)
          ((ledgerAssignmentB output leaf select).terminalFactor_le_one positive small
            original)).trans_eq (one_mul 1))
        1 state zero
      have inside := event 1 state plain
      have ψEq : ψ (ThirtyThreeB.leafReader R.data R.wf ∅ d state) = πp state := by
        show Ebox.indicator (edgeLinkMajorantB d p.epsilon h₁ h₂)
          (ThirtyThreeB.leafReader R.data R.wf ∅ d state) = πp state
        rw [Set.indicator_of_mem inside, πpRead state]
      change packet.1.lift (fun _ original => G original *
          (H original * (ledgerAssignmentB output leaf select).terminalFactor original)) 1 state ≤
        ψ (ThirtyThreeB.leafReader R.data R.wf ∅ d state) *
          packet.1.lift (fun _ original => G original * (H original * matchedFactor original))
            1 state
      rw [ψEq, ← pulled]
      exact packet.2.mono _ _ (fun _ original => mul_le_mul' le_rfl (upper original)) 1 state

end Matched

/-! ## The terminal of the ledger route at witness choices -/

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

private theorem ofReal_ledger_terminal_leW {wN We m X fN P a : ℝ} (n : ℕ) (hwN : 0 ≤ wN)
    (hWe : 0 ≤ We) (hm : 0 ≤ m) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (block : wN * m ≤ a * fN) (empty : We * X ≤ a ^ n * P) :
    ENNReal.ofReal (wN * We) * ENNReal.ofReal (m * X) ≤
      ENNReal.ofReal (a ^ (1 + n)) * ENNReal.ofReal (fN * P) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hwN hWe), ← ENNReal.ofReal_mul (pow_nonneg ha _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    wN * We * (m * X) = (wN * m) * (We * X) := by ring
    _ ≤ (a * fN) * (a ^ n * P) :=
      mul_le_mul block empty (mul_nonneg hWe hX) ((mul_nonneg hwN hm).trans block)
    _ = a ^ (1 + n) * (fN * P) := by ring

/-- **The weighted terminal of the ledger route, with its (9.78) ledger
bound, at witness choices.** Below the terminal threshold, given
`MatchedEmptyTerminalBW`: one cost `t` with the weighted terminal transfer, at
choices satisfying `IncomingWitnessB`, of the ledger weight at the terminal index
and the terminal factor of the ledger assignment, and, for every `c₁ ≥ 2` and `K₁ ≥ max 0 terminalLogExponent`, the
terminal bound of `sector_constant_le_nineEightyOneB_ledger` with the relieved
empty-end factors of the actual ledger. The first run component is a `{44}`
(the regularity-free certificate of the run, `terminal_fortyFour_certificateRFB`),
a `{4}` good only through an initial link (its link of `firstFourLinksB`), or
carries a terminal certificate. -/
theorem exists_weighted_terminal_ledger_transfer_and_boundBW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (matched : MatchedEmptyTerminalBW p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv
          ((ledgerAssignmentB output leaf select).weight
            ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
          (ledgerAssignmentB output leaf select).terminalFactor t) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        ENNReal.ofReal (prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
            emptyGainWeightCore output leaf) * t ≤
          ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
            (1 + RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
          ENNReal.ofReal (prefixBlockFactorB output leaf select (terminalIndexB output leaf select) *
            ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
              (actualLedgerB output leaf select).relievedFactor e) := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have weightN : ∀ original, (ledgerAssignmentB output leaf select).weight
      ((refinePlanB select (outputMolecule output.word leaf)).length - 1) original ≤ 1 :=
    fun original => (ledgerAssignmentB output leaf select).weight_le_one positive epsilonOne _
      original
  have pairThresholdLe : goodFourThreshold d input.tau ≤ terminalThreshold d input.tau :=
    le_max_left _ _
  have fortyFourThresholdLe : goodFortyFourThreshold d input.tau ≤
      terminalThreshold d input.tau :=
    (le_max_left _ _).trans (le_max_right _ _)
  have smallOf : ∀ {threshold : ℝ}, threshold ≤ terminalThreshold d input.tau →
      p.epsilon ≤ Real.exp (-threshold) := fun le =>
    small.trans (Real.exp_le_exp.mpr (neg_le_neg le))
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon :=
    (farThreshold_pos positive).le
  have badNonnegative : 0 ≤ p.epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have logNonnegative : ∀ K : ℝ, 0 ≤ |Real.log p.epsilon| ^ K := fun K =>
    Real.rpow_nonneg (abs_nonneg _) K
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  obtain ⟨m, mNonnegative, block, transfer⟩ : ∃ m : ℝ, 0 ≤ m ∧
      (∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        prefixGainWeightB output leaf select (terminalIndexB output leaf select) * m ≤
          (c₁ * |Real.log p.epsilon| ^ K₁) *
            prefixBlockFactorB output leaf select (terminalIndexB output leaf select)) ∧
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv
          ((ledgerAssignmentB output leaf select).weight
            ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
          (ledgerAssignmentB output leaf select).terminalFactor
          (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
              RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
            (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) := by
    by_cases fortyFourCase : ∃ X : (output.word.target leaf.1).incidence.CutComponent,
        (outputMolecule output.word leaf)[0]? = some X ∧ X.IsFortyFour
    · -- a first `{44}`: the regularity-free certificate
      obtain ⟨X, lookup, ff⟩ := fortyFourCase
      obtain ⟨shape, positionsNear, velocitiesNear⟩ :=
        terminal_fortyFour_certificateRFB output leaf select noTwo lookup ff
      have mNonnegative : 0 ≤ p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv :=
        mul_nonneg (Real.rpow_nonneg positive.le _) (logNonnegative _)
      refine ⟨_, mNonnegative, fun c₁ K₁ two_le_c₁ _ exponent =>
        terminal_fortyFour_blockB output leaf select lookup ff positive epsilonOne logOne c₁ K₁
          (by linarith) Cx Cv (((le_max_left _ _).trans (le_max_right _ _)).trans exponent),
        fun alpha choices orientations witness schedule theta => ?_⟩
      have bound := fortyFour_event_massRFB hd pieceWf shape input.tau positive
        (smallOf fortyFourThresholdLe) Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
          unaffected) (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at bound
      exact weighted_terminal_matched_event_transferBW p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv Cx
          _ weightN (matched alpha choices orientations witness schedule theta)
        epsilonOne
        (goodFortyFourEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx
          Cv (prefixPieceCenterB p output leaf select noTwo alpha
            (terminalIndexB output leaf select) ∅ unaffected)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.first)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.last))
        (measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _) _ mNonnegative bound
        (fun scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected Cx radiusBound scalar parent nonzero,
            fortyFour_near_of_portsB p hd two f0 finite output leaf select noTwo choices
              orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
              Bq BqNonnegative solutionBound alpha Cv (terminalIndexB output leaf select)
              (terminalIndexB_guard output leaf select) ∅ unaffected shape.first shape.last
              positionsNear velocitiesNear scalar parent nonzero⟩)
    · by_cases linkOnly : ∃ X : (output.word.target leaf.1).incidence.CutComponent,
          (outputMolecule output.word leaf)[0]? = some X ∧ X.IsFour ∧
          InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X ∧
          ¬ InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∧
          ¬ (∃ a, X.atoms = {a} ∧ ∃ ei ej : (output.word.target leaf.1).incidence.Port,
              X.EndPairAt a ei ej ∧
              ((goodnessContext input output.word leaf).VelocitiesNear
                  ((output.word.target leaf.1).incidence.portEdge ei)
                  ((output.word.target leaf.1).incidence.portEdge ej) ∨
                (goodnessContext input output.word leaf).PositionsNear
                  ((output.word.target leaf.1).incidence.portEdge ei)
                  ((output.word.target leaf.1).incidence.portEdge ej)))
      · -- a first `{4}` good only through an initial link: its link on the piece
        obtain ⟨X₀, lookup₀, four₀, good₀, unmarked₀, notPair₀⟩ := linkOnly
        obtain ⟨l₀, member⟩ := firstFourLinksB_nonempty output leaf select lookup₀ four₀ good₀
          unmarked₀ notPair₀
        obtain ⟨X, lookup, four, a, atomsA, ei, ej, endPair, reads, -⟩ :=
          (mem_firstFourLinksB output leaf select l₀).mp member
        obtain ⟨shape, ki, kj, kDifferent, legal, Pi, Pj, hPi, hPj, edgeI, edgeJ⟩ :=
          terminal_four_end_pair_slotsB output leaf select noTwo lookup four a atomsA ei ej endPair
        have pieceOne : (terminalPieceB output leaf select noTwo).incidence.atomCount = 1 :=
          (terminalPieceB_atomCount output leaf select noTwo).trans
            (terminal_atomCount_of_fourB output leaf select noTwo lookup four)
        set mnear := p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv with mnearDef
        set mbox := p.epsilon ^ (-((d : ℝ) - 1)) * |Real.log p.epsilon| ^ fourLogExponent d Cx Cv
          with mboxDef
        have mnearNonnegative : 0 ≤ mnear :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg positive.le _) badNonnegative)
            (logNonnegative _)
        have mboxNonnegative : 0 ≤ mbox := mul_nonneg badNonnegative (logNonnegative _)
        have pairRead : ∀ original, TargetRegularB output leaf original →
            linkFactorB output leaf l₀ original =
              edgeLinkMajorantB d p.epsilon
                (terminalPieceOriginalEdgeB output leaf select noTwo (shape.slot ki))
                (terminalPieceOriginalEdgeB output leaf select noTwo (shape.slot kj)) original := by
          intro original regular
          have readsPorts : LinkReadsB output leaf l₀
              ((output.word.target leaf.1).incidence.portEdge
                ((terminalRemainderB output leaf select noTwo).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((terminalRemainderB output leaf select noTwo).port Pj)) := by
            rw [hPi, hPj]
            exact reads
          rw [← prefix_ports_majorant_eq_linkFactorB output leaf select noTwo
            (terminalIndexB output leaf select) l₀ Pi Pj readsPorts original regular]
          unfold terminalPieceOriginalEdgeB
          rw [edgeI, edgeJ]
        refine ⟨mnear + RawIncidence.farThreshold d p.epsilon * mbox,
          add_nonneg mnearNonnegative (mul_nonneg farNonnegative mboxNonnegative),
          fun c₁ K₁ two_le_c₁ _ exponent => terminal_link_four_blockB output leaf select lookup
            four positive epsilonOne logOne c₁ K₁ two_le_c₁ Cx Cv exponent,
          fun alpha choices orientations witness schedule theta => ?_⟩
        let centers := prefixPieceCenterB p output leaf select noTwo alpha
          (terminalIndexB output leaf select) ∅ unaffected
        have boxMass := isolated_four_kernel_box_mass_le (terminalPieceB output leaf select noTwo)
          pieceWf (by omega) (canonicalSchedule pieceWf)
          (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
            unaffected)
          (canonicalFamily pieceWf) pieceOne
          (fixed_output_single_bottom_shapeB _ _ ∅ _ _ pieceOne)
          (terminalPieceB output leaf select noTwo).layers input.tau positive
          (smallOf ((fourThreshold_le_goodFourThreshold d input.tau).trans pairThresholdLe)) Cx Cv
          centers (fun _ => 0)
        rw [isolatedKernel, Kernel.const_apply] at boxMass
        have nearMass := isolated_good_four_kernel_event_mass_le
          (terminalPieceB output leaf select noTwo) pieceWf hd shape.schedule
          (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
            unaffected)
          shape.presentations shape.one
          (fixed_output_single_bottom_shapeB _ _ ∅ shape.schedule shape.presentations shape.one)
          ki kj kDifferent legal (terminalPieceB output leaf select noTwo).layers input.tau positive
          (smallOf pairThresholdLe) Cx Cv centers 0 (fun _ => 0)
        rw [isolatedKernel, Kernel.const_apply] at nearMass
        exact weighted_terminal_matched_pair_transferBW p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta tau_same beta betaPositive Bq gamma q ell before
          highest T horizon BqNonnegative solutionBound alpha Cv Cx
          _ weightN (matched alpha choices orientations witness schedule theta) epsilonOne
          (boxEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx Cv
            centers)
          (goodFourEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx Cv
            centers (shape.slot ki) (shape.slot kj) 0)
          (measurableSet_boxEvent _ _ _ _ _ _) (measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
          (shape.slot ki) (shape.slot kj) (fun x inside close => ⟨inside, Or.inl close⟩)
          (covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
            unaffected Cx radiusBound)
          mbox mnear mboxNonnegative mnearNonnegative boxMass nearMass member pairRead
      · -- otherwise a terminal certificate exists
        have certificate := terminal_certificateB_of_links output leaf select noTwo
          (fun X lookup four good unmarked notPair =>
            absurd ⟨X, lookup, four, good, unmarked, notPair⟩ linkOnly)
          (fun X lookup ff => absurd ⟨X, lookup, ff⟩ fortyFourCase)
        obtain ⟨m, mNonnegative, block, events⟩ := exists_terminal_piece_eventB p hd two f0 finite
          output leaf select noTwo tau_same beta betaPositive q ell before highest T horizon Bq
          BqNonnegative solutionBound Cv Cx radiusBound small certificate
        refine ⟨m, mNonnegative, fun c₁ K₁ two_le_c₁ K₁Nonnegative exponent =>
          block c₁ K₁ (by linarith) K₁Nonnegative exponent,
          fun alpha choices orientations witness schedule theta => ?_⟩
        obtain ⟨Epiece, measurablePiece, mass, support⟩ := events alpha
        exact weighted_terminal_matched_event_transferBW p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv Cx
          _ weightN (matched alpha choices orientations witness schedule theta)
          epsilonOne Epiece measurablePiece m mNonnegative mass
          (support choices orientations schedule theta)
  refine ⟨_, transfer, fun c₁ K₁ two_le_c₁ K₁Nonnegative exponent => ?_⟩
  have emptyExponent : emptyEndLogExponent d Cx Cv ≤ K₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans exponent
  have paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (matchedLinksB output leaf).card + (actualLedgerB output leaf select).relocated.card +
        (actualLedgerB output leaf select).unpaid.card := by
    rw [actualLedgerB_relocated, actualLedgerB_unpaid, Finset.card_empty, add_zero]
    exact goodEmptyCount_le_actual output leaf
  have relieved := terminal_empty_link_ledger_relievedB output leaf (actualLedgerB output leaf select)
    positive epsilonOne logOne c₁ K₁ two_le_c₁ Cx Cv emptyExponent (matchedLinksB output leaf).card
    (card_matchedLinksB_le output leaf) paid
  rw [mul_assoc m]
  exact ofReal_ledger_terminal_leW _ (prefixGainWeightB_nonneg output leaf select positive _)
    (emptyGainWeightCore_nonneg output leaf positive) mNonnegative
    (mul_nonneg (pow_nonneg (emptyEndMass_nonneg d positive Cx Cv) _)
      (pow_nonneg (mul_nonneg zero_le_two farNonnegative) _))
    (mul_nonneg (by linarith) (logNonnegative _)) (block c₁ K₁ two_le_c₁ K₁Nonnegative exponent)
    relieved

end Dispatch

/-! ## The named inputs at witness choices, and the deficit input for admissible outputs -/

section Inputs

/-- **A per-output admissibility predicate** on the output cores of the
relaxed-link chart. -/
abbrev OutputAdmissibleB (d : ℕ) : Type :=
  ∀ {source : InitialGainMolecule} {constants : Constants} {epsilon : ℝ}
    {input : QualifiedSourceInput source .regular d epsilon}, PerLeafCore constants input → Prop

/-- **The deficit ledger input at incoming-witness choices, for admissible
outputs**: `LedgerDeficitWitnessTransfersInputW` with every output core required
to satisfy `Admissible` (alongside `ThirtyThreeBSeparatedOnRestrictionCore`);
everything else is identical. -/
def LedgerDeficitWitnessTransfersInputWS (d Gamma : ℕ) (hd : 2 ≤ d)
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
          (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
            source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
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

/-- The witness input implies its restriction to admissible outputs. -/
theorem ledgerDeficitWitnessTransfersInputWS_of_W {d Gamma : ℕ} {hd : 2 ≤ d}
    (W : LedgerDeficitWitnessTransfersInputW d Gamma hd) (Admissible : OutputAdmissibleB d) :
    LedgerDeficitWitnessTransfersInputWS d Gamma hd Admissible := by
  intro beta Bq betaPositive BqNonnegative layers Cv CvOne
  obtain ⟨c₁, K₁, c₁One, K₁Nonnegative, rest⟩ :=
    W beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨c₁, K₁, c₁One, K₁Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilon0, positive0, rest'⟩ := rest Delta DeltaSmall
  exact ⟨epsilon0, positive0, fun p dimensionEq layersEq GammaEq small logSmall tauRange two f0
    finite source constants input capLayer member tau_same density_same rhoOne output noTwo
    separated _ => rest' p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite
      source constants input capLayer member tau_same density_same rhoOne output noTwo separated⟩

/-- **The named input of the ledger route at witness choices, at one leaf** (at
the Definition 9.4 selection `normalThreeSelectCore`): the terminal integration
of the matched empty ends at witness choices and the ledger weight
(`MatchedEmptyTerminalBW`) at every `γ ≥ 0` and every `Cx ≥ 0` with the radius
bound. -/
structure LedgerRouteLeafInputsBW {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {source : InitialGainMolecule} {constants : Constants}
    {input : QualifiedSourceInput source .regular d p.epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv : ℝ) : Prop where
  /-- The terminal integration of the matched empty ends at witness choices. -/
  matchedTerminal : ∀ (gamma : ℝ), 0 ≤ gamma → ∀ (Cx : ℝ), 0 ≤ Cx →
    (∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) →
    MatchedEmptyTerminalBW p hd two f0 finite output leaf (normalThreeSelectCore output leaf) noTwo
      beta Bq gamma q ell before highest Cv Cx

/-- **The named inputs of the ledger route at witness choices, for admissible
outputs**: the binders of `LedgerRouteNamedInputsB` with every output core
admissible; every leaf carries `LedgerRouteLeafInputsBW`. -/
def LedgerRouteNamedInputsBW (d Gamma : ℕ) (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d) :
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
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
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

/-- **The deficit ledger input at witness choices, for admissible outputs, from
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
theorem ledgerDeficitWitnessTransfersInputWS_of_matchedEmptyBW (d Gamma : ℕ)
    (hd : 2 ≤ d) (Admissible : OutputAdmissibleB d)
    (inputs : LedgerRouteNamedInputsBW d Gamma hd Admissible) :
    LedgerDeficitWitnessTransfersInputWS d Gamma hd Admissible := by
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
    input capLayer member tau_same density_same rhoOne output noTwo separated admissible q ell before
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
    exact ellHi_le_of_memberB p capLayer source member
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
    source constants input capLayer member tau_same density_same rhoOne output noTwo separated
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

/-- **The admissibility of the cell symmetrization**: no O-born empty end, and
every leaf cell invariant under grafting the source empty-end coordinates of a
donor (`symmSourceB`). -/
def SymmetrizedAdmissibleB (d : ℕ) : OutputAdmissibleB d :=
  fun {source} {_} {_} {input} output =>
    NoOBornEmptyEndCore output ∧
      ∀ (leaf : Leaf output.word)
        (w s : Definition73RealAssociatedVariables d source.molecule.data.incidence),
        symmSourceB input.full w s ∈ originalCell input output.word leaf ↔
          s ∈ originalCell input output.word leaf

/-- **The named inputs at witness choices from the terminal theorem**, for the
admissibility of the cell symmetrization. -/
theorem ledgerRouteNamedInputsBW_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (target : MatchedEmptyTerminalWTargetB d hd) :
    LedgerRouteNamedInputsBW d Gamma hd (SymmetrizedAdmissibleB d) := by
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

/-- **The deficit input at witness choices, for the outputs admissible for the
cell symmetrization, from the terminal theorem.** -/
theorem ledgerDeficitWitnessTransfersInputWS_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (target : MatchedEmptyTerminalWTargetB d hd) :
    LedgerDeficitWitnessTransfersInputWS d Gamma hd (SymmetrizedAdmissibleB d) :=
  ledgerDeficitWitnessTransfersInputWS_of_matchedEmptyBW d Gamma hd _
    (ledgerRouteNamedInputsBW_of_target d Gamma hd target)

end Inputs

end

end Boltzmann.Estimates.Section92ActualLinkLedgerWitnessB
