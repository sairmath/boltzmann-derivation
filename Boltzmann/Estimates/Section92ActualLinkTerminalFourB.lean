module

public import Boltzmann.Estimates.Section92ActualLinkTerminalReadingB
public import Boltzmann.Estimates.Section92ActualTerminalFourCertificateB
public import Boltzmann.Estimates.Section92ActualLinkReadOnceB

/-!
# A first `{4}` good only through an initial link, at the terminal of the fold

Locked arXiv:2408.07818v3: Definition 9.4(3e) (printed pp. 83–84), Proposition
9.2(2), (9.16)–(9.17) (p. 77), Proposition 9.1(3) (p. 76), the remark before
(9.78) and (9.78) (p. 89): "in the initial link case ... we should extract the
indicator function `1_{e₁∼in e₂}` from `1_L^ε` and bound `I_{M_j} ∘ 1_{e₁∼in e₂}`
instead".

The terminal certificate `TerminalBlockCertificateB` has no case for a first
run component that is a `{4}` good only through an initial link `(eᵢ, eⱼ) ∈ L`
(its box case needs the component not good or marked, its pair case a near end
pair); the premise `linkFour` of `terminal_certificateB_of_links` cannot be met
by a certificate for such a leaf. This module integrates that component at the
terminal with the factor of its link:

* `weighted_terminal_piece_pair_link_transferB`: the weighted terminal transfer
  of a terminal factor that is, on regular target states, the product of the
  majorants of the empty-end links times the majorant of two terminal-piece
  edges `h₁`, `h₂`. The pair majorant is split as `1_{|x_h₁ − x_h₂| ≤ ε^(1-υ)} + ε^υ`;
  the near part lies in a piece event `E_near` (for a `{4}` piece, the (9.16)
  pair event), the far part in the box: cost
  `(m_near + ε^υ m_box) · emptyEndMass ^ #ee · (2 ε^υ) ^ #(linked empty ends)`.
* `terminal_four_end_pair_slotsB`: an end pair `eᵢ ≠ eⱼ` of a first `{4}` is a
  legal pair of slots of the terminal piece, whose piece edges read the
  remainder ports of `eᵢ`, `eⱼ`.
* `firstFourLinksB`: the source links read on an end pair of a first `{4}` and
  read at no link node before the terminal index; `firstFourLinksB_nonempty`:
  a first `{4}` good only through an initial link has one (its block at the
  terminal index is a link node reading the link, and `linkReadOnceB`);
  `extendedTerminalAssignmentB`: the canonical node links with the terminal
  links of the empty ends and these links (disjoint from the node links), valid
  under `LinkReadOnceB`.
* `exists_weighted_terminal_extended_transfer_and_boundB`: the weighted
  terminal of the extended assignment with its (9.78) bound: through a
  certificate when the first component is not a `{4}` good only through a link,
  and through the link of `firstFourLinksB` otherwise
  (`terminal_link_four_blockB`).

## Nonclaims

The once-gain count `paid` of the empty ends is a premise of
`exists_weighted_terminal_extended_transfer_and_boundB`; it fails for a leaf
with an atom-free initial-link tree (`Section92ActualLinkDeficitAbsorptionB`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkTerminalFourB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualPrefixBlockReaderB
open Section92ActualGoodThreeTransfersB Section92ActualGoodThreeEventParent
open Section92ActualGoodThreeEventChart (SerialSlots)
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualTerminalFourCertificateB
open Section92ActualPrefixPortIdentificationB Section92ActualGoodFourTransferB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open Section92ActualLinkTerminalReadingB Section92ActualLinkLeafRouteB
open Section92ActualLinkReadOnceB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The weighted terminal transfer with a pair of piece edges -/

section PairLink

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A weighted terminal transfer is monotone in the terminal factor.** -/
theorem terminal_weighted_transfer_mono_factorB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H Tfactor Tfactor' : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞) (t : ℝ≥0∞)
    (le : ∀ original, Tfactor' original ≤ Tfactor original)
    (transfer : PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor t) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor' t := by
  intro C inventory
  refine le_trans (mul_le_mul' le_rfl (lintegral_mono fun state => ?_)) (transfer C inventory)
  exact (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest _ _).2.mono _ _
      (fun _ original => mul_le_mul' le_rfl (mul_le_mul' le_rfl (le original))) 1 state

/-- **The weighted terminal transfer with the majorant of two piece edges.**
The setup of `weighted_terminal_piece_link_transferB` with two piece events: a
box `E_box` carrying the piece reading on the support of the unweighted
terminal lift (mass at most `m_box`), and a near event `E_near` containing
every state of `E_box` at which the piece edges `h₁`, `h₂` are within
`ε^(1-υ)` (mass at most `m_near`). The terminal factor is, on regular target
states, the product of the majorants of the empty-end links times the majorant
of `h₁`, `h₂`; it transfers with cost
`(m_near + ε^υ m_box) · emptyEndMass ^ #ee · (2 ε^υ) ^ #(linked empty ends)`:
the pair majorant is at most the near indicator plus `ε^υ`
(`edgeLinkMajorantB_le_near_add_far`), and both parts are integrated by
`normalized_empty_selection_link_le`. -/
theorem weighted_terminal_piece_pair_link_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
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
    {ι : Type*} (links : Finset ι)
    (g : ι → (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge)
    (h : ι → (terminalPieceB output leaf select noTwo).incidence.Edge)
    (H Tfactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (weightOne : ∀ original, H original ≤ 1)
    (factorRead : ∀ original, TargetRegularB output leaf original →
      Tfactor original = (∏ i ∈ links, edgeLinkMajorantB d p.epsilon
        (terminalEmptyOriginalEdgeB output leaf select noTwo (g i))
        (terminalPieceOriginalEdgeB output leaf select noTwo (h i)) original) *
          edgeLinkMajorantB d p.epsilon (terminalPieceOriginalEdgeB output leaf select noTwo h₁)
            (terminalPieceOriginalEdgeB output leaf select noTwo h₂) original) :
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor
      (ENNReal.ofReal ((mnear + RawIncidence.farThreshold d p.epsilon * mbox) *
          emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card)) := by
  intro C inventory
  let R := terminalRemainderB output leaf select noTwo
  have unaffected := terminal_unaffectedB output leaf select noTwo
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let πe : Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞ := fun state =>
    ∏ i ∈ links, edgeLinkMajorantB d p.epsilon (isolatedFreeEdgeB R.data R.wf ∅ unaffected (g i))
      (isolatedPieceEdgeB R.data R.wf ∅ unaffected (h i)) state
  let πp : Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞ := fun state =>
    edgeLinkMajorantB d p.epsilon (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)
      (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂) state
  let π : Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞ := fun state =>
    πe state * πp state
  change GaussianInventoryAtB packet.1 gamma (fun original => G original * H original) C
    at inventory
  have finiteπ : ∀ state, π state ≠ ⊤ := fun state =>
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => edgeLinkMajorantB_ne_top p.epsilon _ _ state)
      (edgeLinkMajorantB_ne_top p.epsilon _ _ state)
  have measurableπe : Measurable πe :=
    Finset.measurable_prod _ fun i _ => measurable_edgeLinkMajorantB p.epsilon _ _
  have integrandEq : (fun (_ : ℝ≥0∞) original => G original * (H original * Tfactor original)) =
      (fun (_ : ℝ≥0∞) original => G original *
        (π (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select) d
          original) * H original)) := by
    funext b original
    refine speed_gaussian_mul_congr_of_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv q ell before highest
      (fun o => H o * Tfactor o)
      (fun o => π (actualBuildPrefixStateB output leaf select noTwo
        (terminalIndexB output leaf select) d o) * H o) (fun o regular => ?_) original
    show H o * Tfactor o = π (actualBuildPrefixStateB output leaf select noTwo
      (terminalIndexB output leaf select) d o) * H o
    rw [factorRead o regular, mul_comm]
    congr 1
    show _ = πe (actualBuildPrefixStateB output leaf select noTwo
        (terminalIndexB output leaf select) d o) *
      πp (actualBuildPrefixStateB output leaf select noTwo (terminalIndexB output leaf select) d o)
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact (edgeLinkMajorantB_prefix_read p output leaf select noTwo
        (terminalIndexB output leaf select) p.epsilon _ _ o).symm
    · exact (edgeLinkMajorantB_prefix_read p output leaf select noTwo
        (terminalIndexB output leaf select) p.epsilon _ _ o).symm
  have pulled : ∀ state, packet.1.lift
      (fun _ original => G original * (H original * Tfactor original)) 1 state =
        π state * packet.1.lift (fun _ original => G original * H original) 1 state := by
    intro state
    have rewritten := congrArg (fun F => packet.1.lift F 1 state) integrandEq
    exact rewritten.trans (actual_prefix_lift_pull_outB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv (terminalIndexB output leaf select)
      (terminalIndexB_guard output leaf select) π finiteπ (fun _ original => H original) 1 state)
  have liftBound : ∀ state,
      packet.1.lift (fun _ original => G original * H original) 1 state ≤ C := by
    intro state
    have gaussian : ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
          (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo
            (terminalIndexB output leaf select)).2 d state))
    refine (inventory.2 1 state).trans ?_
    rw [div_eq_mul_inv]
    calc
      C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
          (ENNReal.ofReal
            (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
              (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ C * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl gaussian) inverse
      _ = C := by rw [mul_one, mul_one]
  let center : R.data.incidence.Edge → Position d := fun edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo (terminalIndexB output leaf select)
          edge))))
  let freeCenter : (generalCutOutputData R.data R.wf (∅ : Finset R.data.incidence.Atom)
      true).incidence.Edge → Position d :=
    fun edge => center (isolatedFreeEdgeB R.data R.wf ∅ unaffected edge)
  let Ebox' := ThirtyThreeB.leafReader R.data R.wf ∅ d ⁻¹' Ebox ∩
    ActualNativeKeptFreeReadback.freeReader R.data R.wf ∅ d ⁻¹'
      emptyBoxEvent freeCenter (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv)
  let Enear' := ThirtyThreeB.leafReader R.data R.wf ∅ d ⁻¹' Enear ∩
    ActualNativeKeptFreeReadback.freeReader R.data R.wf ∅ d ⁻¹'
      emptyBoxEvent freeCenter (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv)
  have measurableBox' : MeasurableSet Ebox' :=
    ((ThirtyThreeB.measurable_leafReader R.data R.wf ∅ d) measurableBox).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader R.data R.wf ∅ d)
        (measurableSet_emptyBoxEvent freeCenter _ _))
  have measurableNear' : MeasurableSet Enear' :=
    ((ThirtyThreeB.measurable_leafReader R.data R.wf ∅ d) measurableNear).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader R.data R.wf ∅ d)
        (measurableSet_emptyBoxEvent freeCenter _ _))
  have support : ∀ state,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select) 1 state ≠ 0 → state ∈ Ebox' := by
    intro state nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) 1 state ≠ 0 := by
      simpa only [mul_one] using nonzero
    have boxed := covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    refine ⟨event 1 state nonzero, ?_⟩
    intro edge
    rw [isolated_free_phaseB R.data R.wf ∅ unaffected state edge]
    exact ⟨(boxed _).trans (radiusBound _), capped _⟩
  -- the pair majorant: the near indicator on the near event plus `ε^υ`
  have pairSplit : ∀ state ∈ Ebox', πp state ≤
      Enear'.indicator (fun _ => (1 : ℝ≥0∞)) state +
        ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) := by
    intro state inside
    refine (edgeLinkMajorantB_le_near_add_far p.epsilon_positive _ _ state).trans
      (add_le_add ?_ le_rfl)
    unfold edgeLinkNearB
    by_cases close : dist (state.1 (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₁)).1
        (state.1 (isolatedPieceEdgeB R.data R.wf ∅ unaffected h₂)).1 ∈
          Set.Iic (RawIncidence.nearThreshold d p.epsilon)
    · have member : state ∈ Enear' := by
        refine ⟨nearInside _ inside.1 ?_, inside.2⟩
        rw [isolated_piece_phaseB R.data R.wf ∅ unaffected state h₁,
          isolated_piece_phaseB R.data R.wf ∅ unaffected state h₂]
        exact close
      rw [Set.indicator_of_mem close, Set.indicator_of_mem member]
      exact le_of_eq rfl
    · rw [Set.indicator_of_notMem close]
      exact bot_le
  have pointwise : ∀ state, packet.1.lift
      (fun _ original => G original * (H original * Tfactor original)) 1 state ≤
        C * (Enear'.indicator πe state +
          ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox'.indicator πe state) := by
    intro state
    rw [pulled state]
    by_cases zero : packet.1.lift (fun _ original => G original * H original) 1 state = 0
    · rw [zero, mul_zero]
      exact bot_le
    · have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) H weightOne
        1 state zero
      have inside := support state plain
      have split := pairSplit state inside
      rw [Set.indicator_of_mem inside]
      calc π state * packet.1.lift (fun _ original => G original * H original) 1 state ≤
            π state * C := mul_le_mul' le_rfl (liftBound state)
        _ = C * (πe state * πp state) := mul_comm _ _
        _ ≤ C * (πe state * (Enear'.indicator (fun _ => (1 : ℝ≥0∞)) state +
              ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl split)
        _ = C * (Enear'.indicator πe state +
              ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * πe state) := by
            congr 1
            rw [mul_add, mul_comm (πe state) (ENNReal.ofReal _)]
            congr 1
            by_cases member : state ∈ Enear'
            · rw [Set.indicator_of_mem member, Set.indicator_of_mem member, mul_one]
            · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]
  have totalNear := normalized_empty_selection_link_le R.data R.wf R.full d (by omega)
    p.epsilon_positive small Cx Cv CxNonnegative freeCenter Enear measurableNear mnear massNear
    links g h
  have totalBox := normalized_empty_selection_link_le R.data R.wf R.full d (by omega)
    p.epsilon_positive small Cx Cv CxNonnegative freeCenter Ebox measurableBox mbox massBox
    links g h
  rw [prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)] at totalNear totalBox
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon :=
    (farThreshold_pos p.epsilon_positive).le
  have restNonnegative : 0 ≤ emptyEndMass d p.epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
      (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card :=
    mul_nonneg (pow_nonneg (emptyEndMass_nonneg d p.epsilon_positive Cx Cv) _)
      (pow_nonneg (mul_nonneg zero_le_two farNonnegative) _)
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, packet.1.lift (fun _ original => G original * (H original * Tfactor original)) 1
        state ∂actualSource R.data R.wf d p.epsilon ≤ _
  calc _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, C * (Enear'.indicator πe state +
          ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox'.indicator πe state)
            ∂actualSource R.data R.wf d p.epsilon :=
        mul_le_mul' le_rfl (lintegral_mono pointwise)
    _ = C * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          ∫⁻ state, Enear'.indicator πe state ∂actualSource R.data R.wf d p.epsilon +
        ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
            ∫⁻ state, Ebox'.indicator πe state ∂actualSource R.data R.wf d p.epsilon)) := by
        have split : ∫⁻ state, C * (Enear'.indicator πe state +
              ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox'.indicator πe state)
                ∂actualSource R.data R.wf d p.epsilon =
            C * (∫⁻ state, Enear'.indicator πe state ∂actualSource R.data R.wf d p.epsilon +
              ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
                ∫⁻ state, Ebox'.indicator πe state ∂actualSource R.data R.wf d p.epsilon) := by
          calc ∫⁻ state, C * (Enear'.indicator πe state +
                ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox'.indicator πe state)
                  ∂actualSource R.data R.wf d p.epsilon =
              C * ∫⁻ state, (Enear'.indicator πe state +
                ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * Ebox'.indicator πe state)
                  ∂actualSource R.data R.wf d p.epsilon :=
                lintegral_const_mul C ((measurableπe.indicator measurableNear').add
                  ((measurableπe.indicator measurableBox').const_mul _))
            _ = C * (∫⁻ state, Enear'.indicator πe state ∂actualSource R.data R.wf d p.epsilon +
                ∫⁻ state, ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
                  Ebox'.indicator πe state ∂actualSource R.data R.wf d p.epsilon) := by
                rw [lintegral_add_left (measurableπe.indicator measurableNear')]
            _ = _ := by
                rw [lintegral_const_mul _ (measurableπe.indicator measurableBox')]
        rw [split]
        ring
    _ ≤ C * (ENNReal.ofReal (mnear * emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card) +
        ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
          ENNReal.ofReal (mbox * emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card)) := by
        gcongr
    _ = ENNReal.ofReal ((mnear + RawIncidence.farThreshold d p.epsilon * mbox) *
          emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card) * C := by
        rw [mul_comm C]
        congr 1
        rw [mul_assoc mnear, mul_assoc mbox, ← ENNReal.ofReal_mul farNonnegative,
          ← ENNReal.ofReal_add (mul_nonneg mnearNonnegative restNonnegative)
            (mul_nonneg farNonnegative (mul_nonneg mboxNonnegative restNonnegative))]
        congr 1
        ring

end PairLink

/-! ## The block inequality of a first `{4}` good through a link -/

section Block

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The block inequality of a first `{4}` for a mass `ε^υ ε^(-(d-1)) |log ε|^K`**
(the form of `terminal_pair_blockB` for any exponent `K ≤ K₁`). -/
theorem terminal_four_mass_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c K K₁ : ℝ) (one_le_c : 1 ≤ c) (exponent : K ≤ K₁) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log epsilon| ^ K) ≤
      (c * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
  set L := |Real.log epsilon| with LDef
  have logLe : L ^ K ≤ c * L ^ K₁ :=
    (Real.rpow_le_rpow_of_exponent_le logOne exponent).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans logOne) _) one_le_c)
  have badNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have farNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have factorLower : epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) ≤
      prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
    rw [terminal_blockFactor_of_four output leaf select lookup four]
    apply mul_le_mul_of_nonneg_right _ badNonnegative
    split_ifs
    · exact le_rfl
    · exact Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le
  have weightOne := prefixGainWeightB_le_one output leaf select positive small
    (terminalIndexB output leaf select)
  have massNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
      L ^ K :=
    mul_nonneg (mul_nonneg farNonnegative badNonnegative)
      (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  have productNonnegative : 0 ≤ c * L ^ K₁ :=
    mul_nonneg (zero_le_one.trans one_le_c) (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  calc
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) * L ^ K) ≤
        1 * (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) * (c * L ^ K₁)) :=
      mul_le_mul weightOne (mul_le_mul_of_nonneg_left logLe (mul_nonneg farNonnegative
        badNonnegative)) massNonnegative zero_le_one
    _ = (c * L ^ K₁) * (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1))) := by
      ring
    _ ≤ (c * L ^ K₁) * prefixBlockFactorB output leaf select (terminalIndexB output leaf select) :=
      mul_le_mul_of_nonneg_left factorLower productNonnegative

/-- **The block inequality of a first `{4}` good through a link**: the mass
`ε^υ ε^(-(d-1)) |log ε|^K₄ + ε^υ · ε^(-(d-1)) |log ε|^K` of the near (9.16) event
and of the far part of the link split on the box, against `c₁ |log ε|^K₁` times
the factor of the block, for `c₁ ≥ 2` and `K₁ ≥ terminalLogExponent`. -/
theorem terminal_link_four_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c₁ K₁ : ℝ) (two_le_c₁ : 2 ≤ c₁) (Cx Cv : ℝ) (exponent : terminalLogExponent d Cx Cv ≤ K₁) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
            |Real.log epsilon| ^ goodFourLogExponent d Cx Cv +
          RawIncidence.farThreshold d epsilon *
            (epsilon ^ (-((d : ℝ) - 1)) * |Real.log epsilon| ^ fourLogExponent d Cx Cv)) ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
  have half : 1 ≤ c₁ / 2 := by linarith
  have nearPart := terminal_four_mass_blockB output leaf select lookup four positive small logOne
    (c₁ / 2) (goodFourLogExponent d Cx Cv) K₁ half
    (((le_max_right _ _).trans (le_max_left _ _)).trans exponent)
  have farPart := terminal_four_mass_blockB output leaf select lookup four positive small logOne
    (c₁ / 2) (fourLogExponent d Cx Cv) K₁ half
    (((le_max_left _ _).trans (le_max_left _ _)).trans exponent)
  have farEq : RawIncidence.farThreshold d epsilon *
      (epsilon ^ (-((d : ℝ) - 1)) * |Real.log epsilon| ^ fourLogExponent d Cx Cv) =
      epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log epsilon| ^ fourLogExponent d Cx Cv := by
    rw [show RawIncidence.farThreshold d epsilon = epsilon ^ RawIncidence.upsilon d from rfl]
    ring
  rw [farEq, mul_add]
  calc _ ≤ (c₁ / 2 * |Real.log epsilon| ^ K₁) *
          prefixBlockFactorB output leaf select (terminalIndexB output leaf select) +
        (c₁ / 2 * |Real.log epsilon| ^ K₁) *
          prefixBlockFactorB output leaf select (terminalIndexB output leaf select) :=
        add_le_add nearPart farPart
    _ = _ := by ring

end Block

/-! ## The slots of an end pair of a first `{4}` -/

section Slots

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **An end pair of a first `{4}` is a legal slot pair of the terminal piece**
(the slot identification of `terminal_pair_certificateB`): two different slots
`kᵢ`, `kⱼ`, legal at an O atom, whose piece edges read the edges of the
remainder ports of `eᵢ`, `eⱼ`. -/
theorem terminal_four_end_pair_slotsB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (a : (output.word.target leaf.1).incidence.Atom) (atomsA : X.atoms = {a})
    (ei ej : (output.word.target leaf.1).incidence.Port) (endPair : X.EndPairAt a ei ej) :
    ∃ (shape : FourShapeB (terminalPieceB output leaf select noTwo)) (ki kj : Fin 4)
      (_kDifferent : ki ≠ kj)
      (_legal : (terminalPieceB output leaf select noTwo).incidence.atomKind
          (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1))) = .O →
        ({ki, kj} : Finset (Fin 4)) ≠ {0, 2} ∧ ({ki, kj} : Finset (Fin 4)) ≠ {1, 3})
      (Pi Pj : (terminalRemainderB output leaf select noTwo).data.incidence.Port),
      (terminalRemainderB output leaf select noTwo).port Pi = ei ∧
      (terminalRemainderB output leaf select noTwo).port Pj = ej ∧
      isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo) (shape.slot ki) =
        (terminalRemainderB output leaf select noTwo).data.incidence.portEdge Pi ∧
      isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo) (shape.slot kj) =
        (terminalRemainderB output leaf select noTwo).data.incidence.portEdge Pj := by
  have one := terminal_atomCount_of_fourB output leaf select noTwo lookup four
  have bound := terminalIndexB_guard output leaf select
  -- the single atom of the terminal remainder is `a`
  obtain ⟨rest, plan⟩ := refinePlanB_eq_cons_of_isolated output leaf select lookup (Or.inl four)
  have below : terminalIndexB output leaf select <
      (refinePlanB select (outputMolecule output.word leaf)).length := by
    unfold terminalIndexB
    rw [plan, List.length_cons]
    omega
  obtain ⟨-, image, -⟩ := prefixBuildB_of_lt output leaf select noTwo
    (terminalIndexB output leaf select) (Or.inl below)
  have dropEq : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop
      (terminalIndexB output leaf select) =
      [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)] := by
    unfold terminalIndexB
    rw [plan, List.reverse_cons, List.length_cons, Nat.add_sub_cancel]
    have length : rest.length = rest.reverse.length := List.length_reverse.symm
    rw [length, List.drop_left]
  rw [dropEq, atomsOfB_singleton, atomsA] at image
  obtain ⟨site, siteEq⟩ := (image a).mp (Finset.mem_singleton_self a)
  have everyAtom : ∀ y, y = site := by
    intro y
    apply (terminalRemainderB output leaf select noTwo).atom.injective
    have member := (image ((terminalRemainderB output leaf select noTwo).atom y)).mpr ⟨y, rfl⟩
    rw [Finset.mem_singleton.mp member, siteEq]
  have selEq : (∅ : Finset (terminalRemainderB output leaf select noTwo).data.incidence.Atom) =
      Finset.univ.erase site := by
    ext y
    simp only [Finset.notMem_empty, Finset.mem_erase, Finset.mem_univ, and_true, false_iff,
      not_not]
    exact everyAtom y
  -- the remainder ports of `ei`, `ej`
  obtain ⟨atI, atJ, different, -, -, nonserial⟩ := endPair
  obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo
    (terminalIndexB output leaf select) bound
  obtain ⟨Pi, hPi, -⟩ := prefix_port_of_target output leaf select noTwo
    (terminalIndexB output leaf select) bound site ei (by rw [atI, siteEq])
  obtain ⟨Pj, hPj, -⟩ := prefix_port_of_target output leaf select noTwo
    (terminalIndexB output leaf select) bound site ej (by rw [atJ, siteEq])
  -- the terminal piece and its slots
  let pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  let shape : FourShapeB (terminalPieceB output leaf select noTwo) :=
    ⟨canonicalSchedule pieceWf, canonicalFamily pieceWf,
      (terminalPieceB_atomCount output leaf select noTwo).trans one⟩
  let qi := (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false).symm ⟨Pi, by simp⟩
  let qj := (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false).symm ⟨Pj, by simp⟩
  have decodedI : (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false qi).val = Pi :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have decodedJ : (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false qj).val = Pj :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨ki, slotI⟩ := exists_slot_of_port shape.schedule shape.presentations shape.one qi
  obtain ⟨kj, slotJ⟩ := exists_slot_of_port shape.schedule shape.presentations shape.one qj
  have kDifferent : ki ≠ kj := by
    intro same
    rw [same, slotJ] at slotI
    apply different
    rw [← hPi, ← hPj, ← decodedI, ← decodedJ, ← slotI]
  have legal : (terminalPieceB output leaf select noTwo).incidence.atomKind
      (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1))) = .O →
      ({ki, kj} : Finset (Fin 4)) ≠ {0, 2} ∧ ({ki, kj} : Finset (Fin 4)) ≠ {1, 3} := by
    intro kindO
    by_contra illegal
    have pieceSerial := slots_serial shape.schedule shape.presentations shape.one
      (serialSlots_of_illegal kDifferent illegal)
    rw [slotI, slotJ] at pieceSerial
    have decodedSerial := decode_serial_of_selection _ _ site ∅ selEq qi qj pieceSerial
    rw [decodedI, decodedJ] at decodedSerial
    have targetSerial := (faithful Pi Pj).mp decodedSerial
    rw [hPi, hPj] at targetSerial
    apply nonserial _ targetSerial
    have kind := generalCutOutput_atomKind (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false
      (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))
    rw [kindO] at kind
    have atomSite := everyAtom (generalCutOutputAtomEquiv
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false
        (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))).val
    change AtomKind.O = (terminalRemainderB output leaf select noTwo).data.incidence.atomKind
      (generalCutOutputAtomEquiv (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false
          (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))).val at kind
    rw [atomSite, (terminalRemainderB output leaf select noTwo).atomKind, siteEq] at kind
    exact kind.symm
  -- the piece edges of the two slots read the remainder ports
  have edgeOf : ∀ (k : Fin 4) (qq : (terminalPieceB output leaf select noTwo).incidence.Port)
      (P : (terminalRemainderB output leaf select noTwo).data.incidence.Port),
      chartSlotPort (shape.presentations (shape.schedule.atomAt (Fin.cast shape.one.symm
        (0 : Fin 1)))) .bottom k = qq →
      (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false qq).val = P →
      isolatedPieceEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo) (shape.slot k) =
        (terminalRemainderB output leaf select noTwo).data.incidence.portEdge P := by
    intro k qq P slot decoded
    have slotEq : shape.slot k = (terminalPieceB output leaf select noTwo).incidence.portEdge qq := by
      rw [← slot]
      exact slotEdge_eq_portEdge shape.schedule shape.presentations shape.one k
    rw [slotEq, isolatedPieceEdgeB_portEdge, decoded]
  exact ⟨shape, ki, kj, kDifferent, legal, Pi, Pj, hPi, hPj, edgeOf ki qi Pi slotI decodedI,
    edgeOf kj qj Pj slotJ decodedJ⟩

end Slots

/-! ## The terminal links of a first `{4}` and the extended assignment -/

section Links

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A link of a first `{4}`**: a source link read on an end pair of the atom
of the first run component, a `{4}`, and read at no link node before the
terminal index (the block of the first `{4}` itself sits at the terminal
index). -/
def FirstFourLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (l : source.molecule.data.incidence.Link) : Prop :=
  ∃ X : (output.word.target leaf.1).incidence.CutComponent,
    (outputMolecule output.word leaf)[0]? = some X ∧ X.IsFour ∧
    ∃ a, X.atoms = {a} ∧ ∃ ei ej : (output.word.target leaf.1).incidence.Port,
      X.EndPairAt a ei ej ∧
      LinkReadsB output leaf l ((output.word.target leaf.1).incidence.portEdge ei)
        ((output.word.target leaf.1).incidence.portEdge ej) ∧
      ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        ∀ B : BlockB (output.word.target leaf.1).incidence,
        (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
        LinkNodeB output leaf B → ¬ LinkWitnessReadsB output leaf B l

/-- The links of a first `{4}`. -/
def firstFourLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : Finset source.molecule.data.incidence.Link :=
  Finset.univ.filter (FirstFourLinkB output leaf select)

theorem mem_firstFourLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (l : source.molecule.data.incidence.Link) :
    l ∈ firstFourLinksB output leaf select ↔ FirstFourLinkB output leaf select l := by
  unfold firstFourLinksB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The links of a first `{4}` are not node links of the canonical assignment. -/
theorem firstFourLinksB_disjoint_nodeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) :
    Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks
      (firstFourLinksB output leaf select) := by
  rw [Finset.disjoint_left]
  intro l nodeMember fourMember
  obtain ⟨n, below, chosen⟩ := (Finset.mem_filter.mp nodeMember).2
  obtain ⟨B, block, node, reads⟩ := chosenLinkB_spec output leaf select chosen
  obtain ⟨-, -, -, -, -, -, -, -, -, notRead⟩ :=
    (mem_firstFourLinksB output leaf select l).mp fourMember
  exact notRead n below B block node reads

/-- **A first `{4}` good only through an initial link has a link of
`firstFourLinksB`.** Definition 9.4(3e) with no earlier component, no
initial-gain mark and no near end pair leaves the end-pair link
`(eᵢ, eⱼ) ∈ L`; its source link is read by the block of the `{4}` at the
terminal index, a link node, hence (`linkReadOnceB`) at no link node before
it. -/
theorem firstFourLinksB_nonempty (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X)
    (unmarked : ¬ InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms)
    (notPair : ¬ (∃ a, X.atoms = {a} ∧ ∃ ei ej : (output.word.target leaf.1).incidence.Port,
        X.EndPairAt a ei ej ∧
        ((goodnessContext input output.word leaf).VelocitiesNear
            ((output.word.target leaf.1).incidence.portEdge ei)
            ((output.word.target leaf.1).incidence.portEdge ej) ∨
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge ei)
            ((output.word.target leaf.1).incidence.portEdge ej)))) :
    (firstFourLinksB output leaf select).Nonempty := by
  have singleAtom : ∀ {m n : (output.word.target leaf.1).incidence.Atom}, m ≠ n →
      X.atoms ≠ {m, n} := by
    intro m n different same
    obtain ⟨b, atomsB, -⟩ := four
    have card := congrArg Finset.card (atomsB.symm.trans same)
    rw [Finset.card_singleton, Finset.card_pair different] at card
    omega
  obtain ⟨a, atomsA, ei, ej, endPair, linked⟩ : ∃ a, X.atoms = {a} ∧
      ∃ ei ej : (output.word.target leaf.1).incidence.Port, X.EndPairAt a ei ej ∧
        RawIncidence.LinksEdges (goodnessContext input output.word leaf).links
          ((output.word.target leaf.1).incidence.portEdge ei)
          ((output.word.target leaf.1).incidence.portEdge ej) := by
    rcases good with old | ⟨-, marked⟩
    · rcases old with three | pairA | pairB | fortyFour | goodFour
      · obtain ⟨⟨b, atomsB, degreeB⟩, -⟩ := three
        obtain ⟨c, atomsC, degreeC⟩ := four
        have same : b = c := Finset.singleton_injective (atomsB.symm.trans atomsC)
        subst same
        omega
      · obtain ⟨-, m, n, different, same, -⟩ := pairA
        exact (singleAtom different same).elim
      · obtain ⟨-, m, n, different, same, -⟩ := pairB
        exact (singleAtom different same).elim
      · obtain ⟨-, m, n, different, same, -⟩ := fortyFour
        exact (singleAtom different same).elim
      · obtain ⟨-, n, atomsN, branch⟩ := goodFour
        rcases branch with ⟨n', e', ⟨Y, member, -⟩, -⟩ | ⟨ei, ej, endPair, near⟩
        · simp at member
        · rcases near with velocity | position | link
          · exact (notPair ⟨n, atomsN, ei, ej, endPair, Or.inl velocity⟩).elim
          · exact (notPair ⟨n, atomsN, ei, ej, endPair, Or.inr position⟩).elim
          · exact ⟨n, atomsN, ei, ej, endPair, link⟩
    · exact (unmarked marked).elim
  obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
  refine ⟨l, (mem_firstFourLinksB output leaf select l).mpr
    ⟨X, lookup, four, a, atomsA, ei, ej, endPair, reads, ?_⟩⟩
  intro n below B block node witness
  have terminalBlock := terminal_block_eq_of_isolated output leaf select lookup (Or.inl four)
  have node₀ : LinkNodeB output leaf
      (⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence) :=
    Or.inr ⟨rfl, ⟨X, lookup, four⟩, ⟨X, lookup, good⟩,
      fun ⟨Y, lookupY, markedY⟩ => by
        rw [lookup] at lookupY
        obtain rfl := Option.some.inj lookupY
        exact unmarked markedY,
      Or.inl ⟨ei, ej, ⟨X, lookup, a, atomsA, endPair⟩, linked⟩⟩
  have witness₀ : LinkWitnessReadsB output leaf
      (⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence) l :=
    ⟨ei, ej, Or.inl ⟨X, lookup, a, atomsA, endPair⟩, reads⟩
  have same := linkReadOnceB output leaf select n (terminalIndexB output leaf select) B _ l
    block terminalBlock node node₀ witness witness₀
  unfold terminalIndexB at same
  omega

/-- The links of a first `{4}` are not terminal links of an empty end. -/
theorem firstFourLinksB_disjoint_terminalB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Disjoint (terminalLinksB output leaf select noTwo) (firstFourLinksB output leaf select) := by
  rw [Finset.disjoint_left]
  intro l terminalMember fourMember
  obtain ⟨g, h, reads⟩ := (mem_terminalLinksB output leaf select noTwo l).mp terminalMember
  obtain ⟨-, -, -, -, -, ei, ej, -, readsPorts, -⟩ :=
    (mem_firstFourLinksB output leaf select l).mp fourMember
  exact not_linkReads_ports_of_emptyEndB output leaf l
    (terminalEmptyOriginalEdgeB_emptyEndB output leaf select noTwo g) reads ei ej readsPorts

/-- **The extended terminal links**: the terminal links of the empty ends and
the links of a first `{4}`. -/
def extendedTerminalLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Finset source.molecule.data.incidence.Link :=
  terminalLinksB output leaf select noTwo ∪ firstFourLinksB output leaf select

theorem extendedTerminalLinksB_disjointB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks
      (extendedTerminalLinksB output leaf select noTwo) :=
  Finset.disjoint_union_right.mpr ⟨terminalLinksB_disjointB output leaf select noTwo,
    firstFourLinksB_disjoint_nodeB output leaf select⟩

/-- **The extended assignment of a leaf**: the canonical node links, and at the
terminal the links of the empty ends and of a first `{4}`. -/
def extendedTerminalAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    LinkAssignmentB output leaf select :=
  assignmentWithTerminalLinksB (canonicalLinkAssignmentB output leaf select)
    (extendedTerminalLinksB output leaf select noTwo)
    (extendedTerminalLinksB_disjointB output leaf select noTwo)

/-- The extended assignment is valid when no source link is read at two link
nodes. -/
theorem extendedTerminalAssignmentB_valid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (once : LinkReadOnceB output leaf select) :
    LinkAssignmentValidB output leaf select (extendedTerminalAssignmentB output leaf select noTwo) :=
  assignmentWithTerminalLinksB_valid output leaf select _ _ _
    (canonicalLinkAssignmentB_valid output leaf select once)

/-- The terminal factor of the extended assignment is the factor of the empty-end
links times the factors of the links of a first `{4}`. -/
theorem extendedTerminalAssignmentB_terminalFactor (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    (extendedTerminalAssignmentB output leaf select noTwo).terminalFactor original =
      (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor original *
        ∏ l ∈ firstFourLinksB output leaf select, linkFactorB output leaf l original := by
  change ∏ l ∈ terminalLinksB output leaf select noTwo ∪ firstFourLinksB output leaf select,
      linkFactorB output leaf l original = _
  rw [Finset.prod_union (firstFourLinksB_disjoint_terminalB output leaf select noTwo)]
  rfl

/-- The terminal factor of the extended assignment is at most that of the
canonical assignment. -/
theorem extendedTerminalAssignmentB_le_canonicalB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    (extendedTerminalAssignmentB output leaf select noTwo).terminalFactor original ≤
      (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor original := by
  rw [extendedTerminalAssignmentB_terminalFactor]
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun l _ =>
    linkFactorB_le_one output leaf positive small l original)

/-- The terminal factor of the extended assignment is at most that of the
canonical assignment times the factor of one link of a first `{4}`. -/
theorem extendedTerminalAssignmentB_le_linkB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    {l₀ : source.molecule.data.incidence.Link} (member : l₀ ∈ firstFourLinksB output leaf select)
    (original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    (extendedTerminalAssignmentB output leaf select noTwo).terminalFactor original ≤
      (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor original *
        linkFactorB output leaf l₀ original := by
  rw [extendedTerminalAssignmentB_terminalFactor, ← Finset.mul_prod_erase _ _ member]
  refine mul_le_mul' le_rfl ?_
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun l _ =>
    linkFactorB_le_one output leaf positive small l original)

end Links

/-! ## The weighted terminal of the extended assignment -/

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The number of linked empty ends is at most the number of empty ends. -/
theorem terminal_linked_card_leB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card ≤
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  calc (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card ≤
        Fintype.card (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge :=
        Finset.card_le_univ _
    _ = (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.edgeCount :=
        Identity.card
    _ = RawIncidence.GoodnessContext.emptyEndCount
          (terminalRemainderB output leaf select noTwo).data.incidence :=
        empty_selection_free_edgeCount _ _
    _ = _ := prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select)

/-- **The weighted terminal of the extended assignment, with its (9.78)
bound.** Below the terminal threshold, given the terminal certificate of a
first `{44}` (`fortyFourFirst`) and the once-gain count `paid` of the empty
ends (a first `{4}` good only through an initial link uses its link of
`firstFourLinksB`, `firstFourLinksB_nonempty`):
one cost `t` with the weighted terminal transfer of every weight `H ≤ 1` and
the terminal factor of `extendedTerminalAssignmentB`, satisfying
`TerminalBoundB` for every `c₁ ≥ 2` and `K₁ ≥ max 0 terminalLogExponent`. -/
theorem exists_weighted_terminal_extended_transfer_and_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ) (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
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
        (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
          ℝ≥0∞), (∀ original, H original ≤ 1) →
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv H
          (extendedTerminalAssignmentB output leaf select noTwo).terminalFactor t) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))))
  have pairSmall : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have fourSmall : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg
      ((fourThreshold_le_goodFourThreshold d input.tau).trans (le_max_left _ _))))
  by_cases linkOnly : ∃ X : (output.word.target leaf.1).incidence.CutComponent,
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
  · -- a first `{4}` good only through a link: the link split at the terminal piece
    obtain ⟨X₀, lookup₀, four₀, good₀, unmarked₀, notPair₀⟩ := linkOnly
    obtain ⟨l₀, member⟩ := firstFourLinksB_nonempty output leaf select lookup₀ four₀ good₀ unmarked₀
      notPair₀
    obtain ⟨X, lookup, four, a, atomsA, ei, ej, endPair, reads, -⟩ :=
      (mem_firstFourLinksB output leaf select l₀).mp member
    obtain ⟨shape, ki, kj, kDifferent, legal, Pi, Pj, hPi, hPj, edgeI, edgeJ⟩ :=
      terminal_four_end_pair_slotsB output leaf select noTwo lookup four a atomsA ei ej endPair
    have unaffected := terminal_unaffectedB output leaf select noTwo
    have pieceWf := generalCutOutputData_wellFormed
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false
    have pieceOne : (terminalPieceB output leaf select noTwo).incidence.atomCount = 1 :=
      (terminalPieceB_atomCount output leaf select noTwo).trans
        (terminal_atomCount_of_fourB output leaf select noTwo lookup four)
    have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon :=
      (farThreshold_pos positive).le
    have badNonnegative : 0 ≤ p.epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
    have logNonnegative : ∀ K : ℝ, 0 ≤ |Real.log p.epsilon| ^ K := fun K =>
      Real.rpow_nonneg (abs_nonneg _) K
    let mnear := p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
      |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv
    let mbox := p.epsilon ^ (-((d : ℝ) - 1)) * |Real.log p.epsilon| ^ fourLogExponent d Cx Cv
    have mnearNonnegative : 0 ≤ mnear :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg positive.le _) badNonnegative) (logNonnegative _)
    have mboxNonnegative : 0 ≤ mbox := mul_nonneg badNonnegative (logNonnegative _)
    refine ⟨ENNReal.ofReal ((mnear + RawIncidence.farThreshold d p.epsilon * mbox) *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
      (2 * RawIncidence.farThreshold d p.epsilon) ^
        (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card),
      fun alpha choices orientations schedule theta H weightOne => ?_,
      fun c₁ K₁ two_le_c₁ K₁Nonnegative exponent => ?_⟩
    · let centers := prefixPieceCenterB p output leaf select noTwo alpha
        (terminalIndexB output leaf select) ∅ unaffected
      have boxMass := isolated_four_kernel_box_mass_le (terminalPieceB output leaf select noTwo)
        pieceWf (by omega) (canonicalSchedule pieceWf)
        (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
          unaffected)
        (canonicalFamily pieceWf) pieceOne (fixed_output_single_bottom_shapeB _ _ ∅ _ _ pieceOne)
        (terminalPieceB output leaf select noTwo).layers input.tau positive fourSmall Cx Cv
        centers (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at boxMass
      have nearMass := isolated_good_four_kernel_event_mass_le
        (terminalPieceB output leaf select noTwo) pieceWf hd shape.schedule
        (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅
          unaffected)
        shape.presentations shape.one
        (fixed_output_single_bottom_shapeB _ _ ∅ shape.schedule shape.presentations shape.one) ki
        kj kDifferent legal (terminalPieceB output leaf select noTwo).layers input.tau positive
        pairSmall Cx Cv centers 0 (fun _ => 0)
      rw [isolatedKernel, Kernel.const_apply] at nearMass
      have pairRead : ∀ original, TargetRegularB output leaf original →
          (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor original *
              linkFactorB output leaf l₀ original =
            (∏ i ∈ (Finset.univ : Finset {l // l ∈ terminalLinksB output leaf select noTwo}),
              edgeLinkMajorantB d p.epsilon
                (terminalEmptyOriginalEdgeB output leaf select noTwo
                  (terminalLinkEmptyEdgeB output leaf select noTwo i))
                (terminalPieceOriginalEdgeB output leaf select noTwo
                  (terminalLinkPieceEdgeB output leaf select noTwo i)) original) *
              edgeLinkMajorantB d p.epsilon
                (terminalPieceOriginalEdgeB output leaf select noTwo (shape.slot ki))
                (terminalPieceOriginalEdgeB output leaf select noTwo (shape.slot kj)) original := by
        intro original regular
        rw [canonicalTerminalAssignmentB_terminalFactor output leaf select noTwo original regular]
        congr 1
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
      refine terminal_weighted_transfer_mono_factorB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv H
        (fun original => (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor
          original * linkFactorB output leaf l₀ original) _ _
        (fun original => extendedTerminalAssignmentB_le_linkB output leaf select noTwo positive
          epsilonOne member original) ?_
      exact weighted_terminal_piece_pair_link_transferB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx CxNonnegative
        radiusBound emptySmall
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
        mbox mnear mboxNonnegative mnearNonnegative boxMass nearMass Finset.univ
        (terminalLinkEmptyEdgeB output leaf select noTwo)
        (terminalLinkPieceEdgeB output leaf select noTwo) H _ weightOne pairRead
    · exact terminal_bound_of_block_linkB output leaf select positive epsilonOne logOne c₁ K₁
        two_le_c₁ Cx Cv (((le_max_right _ _).trans (le_max_right _ _)).trans exponent) _
        (terminal_linked_card_leB p output leaf select noTwo) paid _
        (add_nonneg mnearNonnegative (mul_nonneg farNonnegative mboxNonnegative))
        (terminal_link_four_blockB output leaf select lookup four positive epsilonOne logOne c₁
          K₁ two_le_c₁ Cx Cv exponent)
  · -- otherwise a terminal certificate exists
    have certificate := terminal_certificateB_of_links output leaf select noTwo
      (fun X lookup four good unmarked notPair =>
        absurd ⟨X, lookup, four, good, unmarked, notPair⟩ linkOnly) fortyFourFirst
    obtain ⟨t, transfer, bound⟩ := exists_weighted_terminal_canonical_transfer_and_boundB p hd two
      f0 finite output leaf select noTwo tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound Cv Cx CxNonnegative radiusBound small
      certificate paid
    exact ⟨t, fun alpha choices orientations schedule theta H weightOne =>
      terminal_weighted_transfer_mono_factorB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv H _ _ t
        (fun original => extendedTerminalAssignmentB_le_canonicalB output leaf select noTwo positive
          epsilonOne original)
        (transfer alpha choices orientations schedule theta H weightOne), bound⟩

end Dispatch

end

end Boltzmann.Estimates.Section92ActualLinkTerminalFourB
