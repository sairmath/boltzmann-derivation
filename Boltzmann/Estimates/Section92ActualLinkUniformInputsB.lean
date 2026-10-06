module

public import Boltzmann.Estimates.Section92ActualLinkDispatchB
public import Boltzmann.Estimates.Section92ActualThirtyThreeATransferB
public import Boltzmann.Estimates.Section92ActualGoodFourTransferB

/-!
# The named node inputs of the link-weighted dispatch, derived

Locked arXiv:2408.07818v3: Definition 9.4(3a), (3b), (3e), (9.46)–(9.47),
(9.50) (printed pp. 83–84); Propositions 9.2(1)–(2), 9.3(1) (pp. 77–79); the
fold (9.74)–(9.80) and the remark before (9.78) (pp. 88–89).

The link-weighted dispatch (`Section92ActualLinkDispatchB`) consumes six named
inputs at the nodes. Four of them are UNIFORM node transfers (every measurable
weight `H ≤ 1`, `PrefixNodeUniformTransferB`); an unweighted transfer does not
give a weighted one, so they are re-derived here from the SAME node steps as
their unweighted producers, through the weighted node steps
(`uniform_kept_three_event_transferB`, `actual_prefix_weighted_isolated_event_transferB`);
every support argument reads only the unweighted prefix lift, which dominates
the weighted one (`actual_prefix_weighted_lift_ne_zeroB`).

* `thirtyThreeAUniformTransfersB_derived`: `ThirtyThreeAUniformTransfersB`, the
  `{3}` node of a good `{33A}` (the steps of `thirtyThreeATransfersB_derived`),
  under `ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)`.
* `goodThreeOtherUniformTransfersB_derived`: `GoodThreeOtherUniformTransfersB`.
  By Definition 9.4(3a) a good unmarked `{3}` block that is neither
  `TimesNear`, nor good through a near end pair, nor through an end-pair or
  external link, is good through the external position condition
  (`blockExternalNearB_of_goodB`); its transfer is the uniform form of
  `goodThree_external_transferB`, whose rate is at most `goodThreeOtherCostB`.
* `goodFourOtherUniformTransfersB_derived`: `GoodFourOtherUniformTransfersB`.
  By Definition 9.4(3e) a good unmarked `{4}` block without an end-pair or
  external link has a near branch (`blockFourNearB_of_goodB`); its transfer is
  the uniform form of `goodFour_near_transferB`, under
  `ε ≤ exp (-goodFourThreshold d τ)`.
* `threeExternalSlotsB_derived`: `ThreeExternalSlotsB` is
  `three_external_slots_derivedB`.
* `fourLinkNearTransfersB_derived`: `FourLinkNearTransfersB`. The ports of the
  end pair or of the external pair are the slots of the one-atom piece of the
  isolated node (`exists_slot_of_port`, `isolatedPieceEdgeB_portEdge`,
  `slotEdge_eq_portEdge`, `serialSlots_of_illegal`) and the external port is a
  port of the free output (`isolatedFreeEdgeB_portEdge`); the transfers are
  `weighted_four_near_pair_transferB`, `weighted_four_near_external_transferB`.

## Nonclaims

The `{44}` transfers `FortyFourUniformTransfersB` are not produced here
(Definition 9.4(3d) does not give the shape certificate). No rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkUniformInputsB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualGoodThreeTransfersB
open Section92ActualGoodThreeEventParent Section92ActualEventDispatchB
open Section92ActualPrefixPortIdentificationB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedEventsB Section92ActualLinkDispatchB
open scoped ENNReal

noncomputable section

/-! ## The `{3}` node of a good `{33A}`, uniformly in the weight -/

section ThirtyThreeA

open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalCThreeNativeEventB Section92ActualPrefixRestrictionSupportB
open Section92ActualThirtyThreeAFoldEvent Section92ActualThirtyThreeAFoldEventO
open Section92ActualGoodThreeEventVolume
open Section92ActualGoodThreeEventChart (SerialSlots)
open Section92ActualPrefixClockSupportB Section92ActualThirtyThreeATransferB
open Section92ActualThirtyThreeAFoldSupport (LinesMeet regular_lines_meet linesMeet_comm
  slotEdge near_clock_of_distinct_layers)
open Section92ActualThirtyThreeANodeCost (farEvent nearEvent farPairs chartSlotEdge
  cChartPresentation cChartSide cChartAtom output_caps measurableSet_farEvent
  measurableSet_nearEvent canonicalEventMass_le_tube_near normalThreeEventMass_le_tube_near)
open Section92ActualThirtyThreeATubeVolume (BondSlot tubeThreshold upsilon_mem_paper_range)

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The `{3}` node of a `{33A}` pair from its chart data and its event
support, uniformly in the weight** (the weighted form of
`thirtyThreeA_event_transferB`): the support statement reads only the
unweighted prefix lift; `uniform_kept_three_event_transferB` replaces
`actual_prefix_kept_three_event_transferB`, with the same tube masses. -/
theorem uniform_thirtyThreeA_event_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (m : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more) m)
    (clockHorizon : ℝ) (clockHorizonNonneg : 0 ≤ clockHorizon)
    (smallTube : p.epsilon ≤ tubeThreshold d clockHorizon)
    (a b c : ℝ)
    (bondEdge fixedEdge : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.Edge)
    (atom : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.Atom)
    (sevenEdge : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        true).incidence.Edge)
    (fixedMem : fixedEdge ∈ (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.fixedEndEdges)
    (slotC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        n).data.incidence.atomKind m = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          (Finset.univ.erase m) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data m),
      actualPrefixNodeB output leaf select noTwo n more =
        PeelNodeB.ofKept (Finset.univ.erase m) (.normalC m kind shape geometry) →
      ∃ slot : BondSlot, bondEdge = chartSlotEdge
        (cChartPresentation (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf m
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full kind shape geometry)
        (cChartSide (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data m geometry)
        slot)
    (slotO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = m →
      actualPrefixNodeB output leaf select noTwo n more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      ∃ slot : BondSlot, slot ≠ .serialFirst ∧ HEq bondEdge (chartSlotEdge
        (normalThreePresentations deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape
          (normalThreeAtom deletion
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape))
        (normalThreeSide deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape) slot))
    (support : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 m ∈ Set.Ioo a b ∧
          parent ∈ farEvent (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf m bondEdge
              fixedEdge atom sevenEdge p.epsilon (RawIncidence.upsilon d) clockHorizon
              (|Real.log p.epsilon| ^ Cv) ∪
            nearEvent m c (RawIncidence.farThreshold d p.epsilon)) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) +
        ENNReal.ofReal (2 * RawIncidence.farThreshold d p.epsilon) *
          collisionLocalizationMass gamma d) := by
  have range := upsilon_mem_paper_range (show 1 ≤ d by omega)
  refine uniform_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more m kept a b _
    ((measurableSet_farEvent _ _ _ _ _ _ _ _ _ _ _).union (measurableSet_nearEvent _ _ _))
    support _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (collisionLocalizationMass_ne_top gammaPositive)⟩)
    ?_ ?_
  · intro kind shape geometry nodeEq free
    obtain ⟨slot, bondIsSlot⟩ := slotC kind shape geometry nodeEq
    exact canonicalEventMass_le_tube_near _ _ m _ kind shape geometry hd p.epsilon_positive gamma
      gammaPositive.le a b (RawIncidence.upsilon d) range clockHorizonNonneg Cv smallTube c
      (RawIncidence.farThreshold d p.epsilon) slot free bondEdge fixedEdge atom sevenEdge
      bondIsSlot fixedMem
  · intro child deletion shape sameSite nodeEq free
    obtain ⟨slot, legal, bondIsSlot⟩ := slotO child deletion shape sameSite nodeEq
    subst sameSite
    exact normalThreeEventMass_le_tube_near deletion _ shape hd p.epsilon_positive gamma
      gammaPositive.le a b (RawIncidence.upsilon d) range clockHorizonNonneg Cv smallTube c
      (RawIncidence.farThreshold d p.epsilon) slot legal free bondEdge fixedEdge atom sevenEdge
      (eq_of_heq bondIsSlot) fixedMem

/-- **The `{3}` node of a good `{33A}` component, uniformly in the weight**
(the weighted form of `thirtyThreeA_block_transferB`, the same chart data and
the same support derivation on the unweighted lift): at an index whose block
is the unselected `{3}` block `{m}` of a good `{33A}` component `{m, n}`, the
node transfers every measurable weight `H ≤ 1` with the `{33A}` cost, provided
`ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)`. -/
theorem uniform_thirtyThreeA_block_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau))
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (pairBlock : BlockThirtyThreeAB output leaf B) (good : BlockGoodB output leaf B) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (thirtyThreeACostB d p.epsilon gamma Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  have targetWf := (output.word.trace leaf.1).target_wellFormed
  have targetFull : (output.word.target leaf.1).incidence.IsFull := targetFullCore output leaf
  obtain ⟨X, lookup, pair⟩ := pairBlock
  have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf)
      ((outputMolecule output.word leaf).take B.source) X := by
    obtain ⟨X', lookup', h⟩ := good
    rw [Option.some.inj (lookup'.symm.trans lookup)] at h
    exact h
  obtain ⟨fm, fn, fmFixed, fmAt, fnFixed, fnAt, alternative, ⟨pm, pmAt, pmBond, pmSees⟩, degM,
    -⟩ := thirtyThreeA_oriented (goodnessContext input output.word leaf) pair
      (isGoodThirtyThreeA_of_isGood pair goodX)
  have inX := block_componentB output leaf select n B block X lookup
  have atomsB := refineComponentB_three_atoms_of_thirtyThreeA inX three pair
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  have siteEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site =
      thirtyThreeAFirst pair := Finset.singleton_injective (atomsEq.symm.trans atomsB)
  have one : (X.fixedPortsAt (thirtyThreeAFirst pair)).card = 1 := by
    have total := card_fixedPortsAt_add_degree targetWf.atomsHaveTwoTopPorts
      targetWf.atomsHaveTwoBottomPorts X (thirtyThreeAFirst pair)
    omega
  -- the bond port of the site lies on an intact segment
  obtain ⟨Pb, hPb, atPb⟩ := prefix_port_of_target output leaf select noTwo n bound site pm
    (by rw [pmAt, siteEq])
  have intactB := (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
    (fun _ => three) site atomsEq Pb).mpr (by rw [hPb]; exact not_dead_of_bond pmBond)
  obtain ⟨qb, hqb⟩ := exists_decodePort_of_site
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site Pb atPb
  -- the fixed end of the node's chart
  obtain ⟨p0, p0Fixed⟩ := exists_fixed_port_of_kept kept
  -- the line of `f_n` reaches an earlier component, still free at this node
  have fnDead := dead_of_portForm_fixed targetFull fnFixed.2
  obtain ⟨y, yEarlier, yOnSegment⟩ := (dead_iff_earlierB output leaf lookup _).mp fnDead
  obtain ⟨ry, ryAt, sameFn⟩ :=
    ((output.word.target leaf.1).incidence.mem_segmentAtoms _ _).mp yOnSegment
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have yRest : y ∈ rest := by
    obtain ⟨Y, earlierY, inY⟩ := mem_atomsUnion yEarlier
    rw [restEq]
    exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
      Y earlierY inY
  obtain ⟨y', hy'⟩ := (image y).mp (Finset.mem_union_right _ yRest)
  have y'Ne : y' ≠ site := by
    intro same
    subst same
    exact Finset.disjoint_left.mp disjoint (by rw [atomsEq]; exact Finset.mem_singleton_self _)
      (hy' ▸ yRest)
  obtain ⟨Py, hPy, atPy⟩ := prefix_port_of_target output leaf select noTwo n bound y' ry
    (by rw [ryAt, hy'])
  let q7 := (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo
    n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
      (Finset.univ.erase site) true).symm
    ⟨Py, by simpa only [atPy, Finset.mem_erase, Finset.mem_univ, and_true,
      decide_eq_true_eq] using y'Ne⟩
  have decoded7 : decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true q7 = Py :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  -- the bond lane of the `{2}` atom
  obtain ⟨rn, rnAt, sameRn⟩ := ((output.word.target leaf.1).incidence.mem_segmentAtoms _ _).mp
    ((output.word.target leaf.1).incidence.mem_segmentAtoms_of_seesAtom pmSees)
  obtain ⟨rnNe, rnNonserial⟩ := bond_fixed_lanes targetFull pair pmBond pmAt rnAt sameRn
    fnFixed.2 fnAt
  -- the clock window of the site and the near window of distinct layers
  have tauNonneg : (0 : ℝ) ≤ (input.tau.1 : ℝ) := NNReal.coe_nonneg _
  set layerM := (source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (thirtyThreeAFirst pair))).val with layerMDef
  set layerN := (source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (thirtyThreeASecond pair))).val
    with layerNDef
  refine uniform_thirtyThreeA_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept
    (prefixClockHorizonB source input.tau) (prefixClockHorizonB_nonneg _ _) smallTube
    (((layerM : ℝ) - 1) * (input.tau.1 : ℝ)) ((layerM : ℝ) * (input.tau.1 : ℝ))
    (((min layerM layerN : ℕ) : ℝ) * (input.tau.1 : ℝ))
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portEdge qb)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portEdge p0)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portAtom p0)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        true).incidence.portEdge q7)
    ((RawIncidence.mem_fixedEndEdges _ _).mpr p0Fixed)
    (fun kind shape geometry _ => bond_cSlot _ _ site _ kind shape geometry qb
      (by rw [hqb]; exact intactB))
    (fun child deletion shape sameSite _ => by
      subst sameSite
      obtain ⟨slot, legal, slotEq⟩ := bond_oSlot deletion _ shape qb (by rw [hqb]; exact intactB)
      exact ⟨slot, legal, heq_of_eq slotEq⟩) ?_
  -- the support of the prefix lift at the node
  intro scalar parent nonzero
  have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound).1.lift
        (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
          leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
    simpa only [mul_one] using nonzero
  have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  obtain ⟨z, member, regularZ, clocksZ, read⟩ :=
    covered_speed_gaussian_actual_prefix_restriction_clockB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  obtain ⟨regularP, portRead, clockRead⟩ := actual_build_prefix_frame_source_readbackB output
    leaf select noTwo n d z regularZ
  rw [read] at regularP portRead clockRead
  have segEq : ∀ {e e' : (output.word.target leaf.1).incidence.Edge},
      (output.word.target leaf.1).incidence.SameMaximalOvSegment e e' → z.1 e = z.1 e' :=
    fun same => targetWf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      (canonicalFamily targetWf) p.epsilon z regularZ same
  have childPort : ∀ qq : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.Port,
      (ActualNormalCFixedReadback.actualFixedReader
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site parent).1
          ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase site) false).incidence.portEdge qq) =
        z.1 ((output.word.target leaf.1).incidence.portEdge
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false qq))) :=
    fun qq => (outputState_port_phase _ _ site false p.epsilon parent regularP qq).trans
      (portRead _)
  have freePort : ∀ qq : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        true).incidence.Port,
      (ActualNativeKeptFreeReadback.freeReader
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site) d
          parent).1
          ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase site) true).incidence.portEdge qq) =
        z.1 ((output.word.target leaf.1).incidence.portEdge
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true qq))) :=
    fun qq => (outputState_port_phase _ _ site true p.epsilon parent regularP qq).trans
      (portRead _)
  -- the values of the chart edges
  have bondValue := childPort qb
  rw [hqb, hPb] at bondValue
  have sevenValue := freePort q7
  rw [decoded7, hPy, ← segEq sameFn] at sevenValue
  have fixedValue := childPort p0
  have p0Affected : RawIncidence.OvSegment.AffectedSegmentPorts.OriginalPortAffected
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
      (Finset.univ.erase site)
      (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0) := by
    by_contra untouched
    exact edgeForm_ne_fixed_of_not_affected _ _
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full _ false p0 untouched
      p0Fixed
  have p0Dead : X.dead ((output.word.target leaf.1).incidence.portEdge
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
        (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0))) := by
    by_contra notDead
    have intact := (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
      (fun _ => three) site atomsEq _).mpr notDead
    exact not_affected_of_segmentIntact _ intact
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.sameMaximalOvSegment_refl
        _) p0Affected
  have p0At : (output.word.target leaf.1).incidence.portAtom
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
        (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0)) =
      thirtyThreeAFirst pair := by
    rw [← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom, decodePort_atom,
      siteEq]
  rw [segEq (sameMaximalOvSegment_of_dead targetWf.linePathWellFormed X one fmFixed.2 fmAt p0At
    p0Dead)] at fixedValue
  have timeValue : (ActualNormalCFixedReadback.actualFixedReader
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site parent).2
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.erase site) false).incidence.portAtom p0) =
      z.2 (thirtyThreeAFirst pair) := by
    rw [ActualNormalCFixedReadback.actualFixedReader_time, clockRead site, siteEq]
  have siteClock : parent.2 site = z.2 (thirtyThreeAFirst pair) := by
    rw [clockRead site, siteEq]
  -- the clocks and the contact of the `{2}` atom
  have windowM := clocksZ (thirtyThreeAFirst pair)
  have windowN := clocksZ (thirtyThreeASecond pair)
  have boundM := abs_le_of_layer_window (AtomLayer.le_upper _) tauNonneg windowM
  have boundN := abs_le_of_layer_window (AtomLayer.le_upper _) tauNonneg windowN
  have contact := lines_meet_of_different_lanes (canonicalFamily targetWf (thirtyThreeASecond pair))
    (regularZ _) rnAt fnAt rnNe rnNonserial
  rw [← segEq sameRn] at contact
  refine ⟨by rw [siteClock]; exact windowM, ?_⟩
  -- the far event, given one alternative of (9.22)
  have far : (p.epsilon ^ (1 - RawIncidence.upsilon d) ≤
        max ‖(z.1 ((output.word.target leaf.1).incidence.portEdge fm)).1 -
            (z.1 ((output.word.target leaf.1).incidence.portEdge fn)).1‖
          ‖(z.1 ((output.word.target leaf.1).incidence.portEdge fm)).2 -
            (z.1 ((output.word.target leaf.1).incidence.portEdge fn)).2‖ ∨
        p.epsilon ^ RawIncidence.upsilon d ≤
          |z.2 (thirtyThreeAFirst pair) - z.2 (thirtyThreeASecond pair)|) →
      parent ∈ farEvent (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portEdge qb)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portEdge p0)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portAtom p0)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            true).incidence.portEdge q7)
        p.epsilon (RawIncidence.upsilon d) (prefixClockHorizonB source input.tau)
        (|Real.log p.epsilon| ^ Cv) := by
    intro alternativeZ
    refine ⟨fun edge => output_caps _ _ _ false _ parent capped edge,
      output_caps _ _ _ true _ parent capped _, by rw [timeValue]; exact boundM,
      z.2 (thirtyThreeASecond pair), boundN, ?_, ?_⟩
    · rw [bondValue, sevenValue]
      exact le_of_eq contact
    · rw [fixedValue, sevenValue, timeValue]
      exact alternativeZ
  rcases alternative with positions | velocities | times | layers
  · exact Or.inl (far (Or.inl (le_max_of_le_left (by
      have h := positions z member
      rwa [dist_eq_norm] at h))))
  · exact Or.inl (far (Or.inl (le_max_of_le_right (by
      have h := velocities z member
      rwa [dist_eq_norm] at h))))
  · exact Or.inl (far (Or.inr (times z member)))
  · by_cases close : |z.2 (thirtyThreeAFirst pair) - z.2 (thirtyThreeASecond pair)| <
        RawIncidence.farThreshold d p.epsilon
    · right
      have distinct : layerM ≠ layerN := by
        intro same
        apply layers
        apply Subtype.ext
        change ((output.word.target leaf.1).layers.atomLayer (thirtyThreeAFirst pair)).1 =
          ((output.word.target leaf.1).layers.atomLayer (thirtyThreeASecond pair)).1
        rw [target_layer_val (output.word.trace leaf.1), target_layer_val (output.word.trace leaf.1)]
        exact same
      show parent.2 site ∈ Set.Ioo _ _
      rw [siteClock]
      exact near_clock_of_distinct_layers tauNonneg windowM windowN distinct close
    · exact Or.inl (far (Or.inr (not_lt.mp close)))

/-- **The named input `ThirtyThreeAUniformTransfersB` of the link-weighted
dispatch, derived** (the uniform form of `thirtyThreeATransfersB_derived`),
under the numerical condition `ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)` of the tube
estimate. -/
theorem thirtyThreeAUniformTransfersB_derived
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ) (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau)) :
    ThirtyThreeAUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv :=
  fun alpha choices orientations schedule theta n more B block three unselected pairBlock good =>
    uniform_thirtyThreeA_block_transferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv smallTube n more B block three
      unselected pairBlock good

end ThirtyThreeA

/-! ## Shapes of a singleton component -/

section Shapes

variable {M : RawIncidence}

/-- A singleton component is not a two-atom component. -/
theorem singleton_ne_pairB {X : M.CutComponent} {a m n : M.Atom} (atoms : X.atoms = {a})
    (different : m ≠ n) (pair : X.atoms = {m, n}) : False := by
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [atoms, Finset.card_singleton] at card
  norm_num at card

/-- A component is not both a `{3}` and a `{4}`. -/
theorem not_isFour_of_isThreeB {X : M.CutComponent} (three : X.IsThree) : ¬ X.IsFour := by
  rintro ⟨b, atomsB, degreeB⟩
  obtain ⟨a, atomsA, degreeA⟩ := three
  have same : a = b := Finset.singleton_injective (atomsA.symm.trans atomsB)
  subst same
  omega

end Shapes

/-! ## The non-link good `{3}`, uniformly in the weight -/

section GoodThree

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

open Section92ActualGoodThreeExternalTransferB

/-- **A good `{3}` through the external position condition, uniformly in the
weight** (the weighted form of `goodThree_external_transferB`, Definition
9.4(3a)(i)): the same ports, intact segments and parent event; the support
reads only the unweighted lift. -/
theorem uniform_goodThree_external_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (notPair : ¬ BlockThirtyThreeAB output leaf B)
    (external : BlockExternalNearB output leaf B) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeRateB d Cv p.epsilon (input.tau.1 : ℝ)) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  have targetWf := (output.word.trace leaf.1).target_wellFormed
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨X, lookup, a, atomsX, e1, e1Fixed, e1At, n', e', live, e, eFree, eAt, nonserial,
    near⟩ := external
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  obtain ⟨threeX, blockAtoms⟩ : X.IsThree ∧ B.atoms = X.atoms := by
    rcases shape with ⟨isThree, atoms⟩ | ⟨pairA, -⟩
    · exact ⟨isThree, atoms⟩
    · exact absurd ⟨X, lookup, pairA⟩ notPair
  have siteEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site = a :=
    Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  -- the one fixed port of the `{3}` atom
  have one : (X.fixedPortsAt a).card = 1 := by
    obtain ⟨b, atomsB, degreeB⟩ := threeX
    have same : b = a := Finset.singleton_injective (atomsB.symm.trans atomsX)
    subst same
    have total := card_fixedPortsAt_add_degree targetWf.atomsHaveTwoTopPorts
      targetWf.atomsHaveTwoBottomPorts X b
    omega
  have eNotDead := not_dead_of_free targetWf.linePathWellFormed targetWf.parentAcyclic X one
    e1Fixed.2 e1At eAt eFree.2 nonserial
  -- the port of `e` at the node's site is intact in the state `{site}`
  obtain ⟨P₁, hP₁, at₁⟩ := prefix_port_of_target output leaf select noTwo n bound site e
    (by rw [eAt, siteEq])
  have intact := (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
    (fun _ => three) site atomsEq P₁).mpr (by rw [hP₁]; exact eNotDead)
  -- the atom `n′` is still free after the node; the port of `e′`
  obtain ⟨Y, earlierY, n'In, e'At, -⟩ := live
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have n'Rest : n' ∈ rest := by
    rw [restEq]
    exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
      Y earlierY n'In
  obtain ⟨y, hy⟩ := (image n').mp (Finset.mem_union_right _ n'Rest)
  have yNe : y ≠ site := by
    intro same
    subst same
    exact Finset.disjoint_left.mp disjoint (by rw [atomsEq]; exact Finset.mem_singleton_self _)
      (hy ▸ n'Rest)
  obtain ⟨P', hP', atP'⟩ := prefix_port_of_target output leaf select noTwo n bound y e'
    (by rw [e'At, hy])
  let q₂ := (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo
    n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
      (Finset.univ.erase site) true).symm
    ⟨P', by simpa only [atP', Finset.mem_erase, Finset.mem_univ, and_true,
      decide_eq_true_eq] using yNe⟩
  have decoded : decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true q₂ = P' :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  -- the clock window of the site
  have gammaNonneg : 0 ≤ gamma := gammaPositive.le
  set aSite := (((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site))).val : ℝ) - 1) *
        (input.tau.1 : ℝ) with aSiteDef
  set bSite := ((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site))).val : ℝ) *
        (input.tau.1 : ℝ) with bSiteDef
  have width : bSite - aSite = (input.tau.1 : ℝ) := by
    rw [aSiteDef, bSiteDef]
    ring
  have portPhase := prefix_port_phaseB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound
  have support : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo aSite bSite ∧
          parent ∈ regularSet (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf p.epsilon ∩
              speedCapSet (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
                (|Real.log p.epsilon| ^ Cv) ∩
            externalPositionEvent
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence P₁
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
                (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
                  (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true q₂))
              (RawIncidence.nearThreshold d p.epsilon) := by
    intro scalar parent nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest n bound).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
      simpa only [mul_one] using nonzero
    have sourceSupport := covered_speed_gaussian_actual_prefix_source_supportB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta tau_same beta
        betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          bound _ scalar parent nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent
          nonzero'
    obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
    refine ⟨sourceSupport.2 site, ⟨sourceSupport.1, capped⟩, ?_⟩
    show dist (parent.1 ((actualBuildPrefixFreeRemainderB output leaf select noTwo
        n).data.incidence.portEdge P₁)).1
      (parent.1 ((actualBuildPrefixFreeRemainderB output leaf select noTwo
        n).data.incidence.portEdge (decodePort (actualBuildPrefixFreeRemainderB output leaf
          select noTwo n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            site true q₂))).1 ≤ RawIncidence.nearThreshold d p.epsilon
    rw [decoded, read P₁, read P', hP₁, hP']
    exact near z member
  rw [← goodThreeRate_eq_rateB d Cv p.epsilon width]
  exact uniform_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
    before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept aSite bSite
    _ (((measurableSet_regularSetB _ _ _).inter (measurableSet_speedCapSetB _ _)).inter
      (measurableSet_externalPositionEventB _ _ _ _)) support _
    (by rw [goodThreeRate_eq_rateB d Cv p.epsilon width]; exact goodThreeRateB_ne_top _ _ _ _)
    (fun kind shape geometry _ free => canonicalEventMass_external_le _ _ site hd _ kind shape
      geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free at₁
      (ne_cSlotPort_zero_of_intact _ _ site _ kind shape geometry at₁ intact) q₂)
    (fun child deletion shape sameSite _ free => by
      subst sameSite
      obtain ⟨notFixed, notSerial⟩ := oSlotPort_zero_of_intact deletion _ shape at₁ intact
      exact normalThreeEventMass_external_le deletion _ shape hd CvNonneg p.epsilon_positive
        small gammaNonneg aSite bSite free at₁ notFixed notSerial q₂)

/-- **The classification of Definition 9.4(3a) at an unselected `{3}` block.**
A good `{3}` block that is not the first block of a `{33A}`, carries no
initial-gain mark, is not `TimesNear`, not good through a near end pair, and
not good through an end-pair link or an external link, is good through the
external position condition. -/
theorem blockExternalNearB_of_goodB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (notPair : ¬ BlockThirtyThreeAB output leaf B)
    (good : BlockGoodB output leaf B) (notNear : ¬ BlockTimesNearB output leaf B)
    (notGain : ¬ BlockGainMarkedB output leaf B) (notPairNear : ¬ BlockPairNearB output leaf B)
    (noEndPair : ¬ BlockEndPairLinkB output leaf B)
    (noExternal : ¬ BlockThreeExternalLinkB output leaf B) :
    BlockExternalNearB output leaf B := by
  obtain ⟨X, lookup, goodX⟩ := good
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  have threeX : X.IsThree := by
    rcases shape with ⟨isThree, -⟩ | ⟨pairA, -⟩
    · exact isThree
    · exact absurd ⟨X, lookup, pairA⟩ notPair
  have old : (goodnessContext input output.word leaf).IsGood
      ((outputMolecule output.word leaf).take B.source) X := by
    rcases goodX with old | ⟨-, marked⟩
    · exact old
    · exact absurd ⟨X, lookup, marked⟩ notGain
  have threeCopy := threeX
  obtain ⟨a₀, atoms₀, -⟩ := threeCopy
  have goodThree : (goodnessContext input output.word leaf).IsGoodThree
      ((outputMolecule output.word leaf).take B.source) X := by
    rcases old with goodThree | pairA | pairB | fortyFour | four
    · exact goodThree
    · obtain ⟨-, n1, n2, different, pair, -⟩ := pairA
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · obtain ⟨-, n1, n2, different, pair, -⟩ := pairB
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · obtain ⟨-, n1, n2, different, pair, -⟩ := fortyFour
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · exact (not_isFour_of_isThreeB threeX four.1).elim
  obtain ⟨-, a, atomsA, e1, e1Fixed, e1At, branch⟩ := goodThree
  rcases branch with ⟨n', e', live, timesNear | ⟨e, eFree, eAt, nonserial, near | link⟩⟩ |
    ⟨ei, ej, endPair, velocity | position | link⟩
  · exact absurd ⟨X, lookup, a, atomsA, n', e', live, timesNear⟩ notNear
  · exact ⟨X, lookup, a, atomsA, e1, e1Fixed, e1At, n', e', live, e, eFree, eAt, nonserial, near⟩
  · exact absurd ⟨e, e', ⟨X, lookup, a, atomsA, e1, e1Fixed, e1At, ⟨n', live⟩, eFree, eAt,
      nonserial⟩, link⟩ noExternal
  · exact absurd ⟨X, lookup, a, atomsA, ei, ej, endPair, Or.inl velocity⟩ notPairNear
  · exact absurd ⟨X, lookup, a, atomsA, ei, ej, endPair, Or.inr position⟩ notPairNear
  · exact absurd ⟨ei, ej, ⟨X, lookup, a, atomsA, endPair⟩, link⟩ noEndPair

/-- **The named input `GoodThreeOtherUniformTransfersB` of the link-weighted
dispatch, derived.** The good `{3}` blocks it covers are good through the
external position condition (`blockExternalNearB_of_goodB`); the uniform
external transfer has the good `{3}` rate, at most `goodThreeOtherCostB`. -/
theorem goodThreeOtherUniformTransfersB_derived
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ) (CvNonneg : 0 ≤ Cv) (small : p.epsilon ≤ 1 / 4) :
    GoodThreeOtherUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv := by
  intro alpha choices orientations schedule theta n more B block three unselected notPair good
    notNear notGain notPairNear noEndPair noExternal
  have external := blockExternalNearB_of_goodB p output leaf select n B block three notPair good
    notNear notGain notPairNear noEndPair noExternal
  exact uniform_transfer_monoB p hd two f0 finite
    (uniform_goodThree_external_transferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg small n more B block
      three unselected notPair external)
    le_self_add (ENNReal.add_ne_top.mpr ⟨goodThreeRateB_ne_top _ _ _ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (collisionLocalizationMass_ne_top gammaPositive))⟩)

end GoodThree

/-! ## The non-link good `{4}`, uniformly in the weight -/

section GoodFour

open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open Section92ActualGoodThreeEventChart
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualGoodFourTransferB

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Good `{4}` with a near support, uniformly in the weight** (the weighted
form of `actual_prefix_isolated_good_four_transferB`): the same (9.16) event and
mass bound, the support given on the unweighted lift. -/
theorem uniform_isolated_good_four_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (xStar : Definition73AllEdgeRealAssociatedVariables d
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        selection).data.incidence → Position d)
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          fourNearEvent p.epsilon (four.slot i) (four.slot j)
            (xStar (ActualNativeKeptFreeReadback.freeReader
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
                parent))) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv)) := by
  intro H measurableH weightOne
  exact actual_prefix_weighted_isolated_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
        index more selection unaffected nodeEq
        (fun free => goodFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            (four.slot i) (four.slot j) (xStar free))
        (fun _ => measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero => by
          have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv index
              (Or.inl (Nat.lt_of_succ_lt more)) H weightOne scalar parent nonzero
          exact ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  plain, near scalar parent plain⟩)
        _ (fun free boundary => isolated_good_four_kernel_event_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          hd four.schedule
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          four.presentations four.one
          (fixed_output_single_bottom_shapeB _ _ selection four.schedule four.presentations
            four.one) i j hij hlegal
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ (xStar free) boundary)

/-- The good `{4}` transfer at the isolated node of `univ.erase site`, from a
non-link branch at the target ports of the site. -/
private theorem uniform_goodFour_site_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        (Finset.univ.erase site)))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept _ (.isolated (Finset.univ.erase site) unaffected))
    (one : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomCount =
      1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (branch : (∃ (P' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P' ≠
          site ∧
        ∃ e : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom e =
            site ∧
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port e))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P'))) ∨
      ∃ Pi Pj : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pi =
            site ∧
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pj =
            site ∧ Pi ≠ Pj ∧
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
              site = .O →
            ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.SerialPortsAt Pi Pj) ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)))) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  have portPhase := prefix_port_phaseB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let pieceWf := generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase site) false
  let four : FourShapeB (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)) :=
    ⟨canonicalSchedule pieceWf, canonicalFamily pieceWf, one⟩
  -- the slot of a port of the site
  have slotOf : ∀ P : R.data.incidence.Port, R.data.incidence.portAtom P = site →
      ∃ k, decodePort R.data R.wf site false
        (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
          (0 : Fin 1)))) .bottom k) = P := by
    intro P atSite
    obtain ⟨qP, decoded⟩ := exists_decodePort_of_site R.data R.wf site P atSite
    obtain ⟨k, slot⟩ := exists_slot_of_port four.schedule four.presentations four.one qP
    exact ⟨k, by rw [slot]; exact decoded⟩
  -- the piece reading at a slot is the restriction state at the target port
  have pieceRead : ∀ (k : Fin 4) (scalar : ℝ≥0∞) parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ∃ z ∈ (goodnessContext input output.word leaf).restriction,
          (∀ P, parent.1 (R.data.incidence.portEdge P) =
            z.1 ((output.word.target leaf.1).incidence.portEdge (R.port P))) ∧
          (ThirtyThreeB.leafReader R.data R.wf (Finset.univ.erase site) d parent).1
              (four.slot k) =
            parent.1 (R.data.incidence.portEdge (decodePort R.data R.wf site false
              (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
                (0 : Fin 1)))) .bottom k))) := by
    intro k scalar parent nonzero
    obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
    refine ⟨z, member, read, ?_⟩
    have slotEq : four.slot k =
        (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.portEdge
          (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
            (0 : Fin 1)))) .bottom k) :=
      slotEdge_eq_portEdge four.schedule four.presentations four.one k
    rw [isolated_piece_phaseB R.data R.wf (Finset.univ.erase site) unaffected, slotEq,
      isolatedPieceEdgeB_portEdge R.data R.wf _ unaffected]
    rfl
  rcases branch with ⟨P', atP', e, atE, near⟩ | ⟨Pi, Pj, atI, atJ, different, nonserial, near⟩
  · -- the external position branch
    obtain ⟨k, slotK⟩ := slotOf e atE
    obtain ⟨j, kj, legal₁, legal₂⟩ := exists_legal_partner k
    let q₂ := (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase site) true).symm
      ⟨P', by simpa only [Finset.mem_erase, Finset.mem_univ, and_true, decide_eq_true_eq]
        using atP'⟩
    have decoded : (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase site) true q₂).val =
        P' := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    let external := (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence.portEdge
      q₂
    refine uniform_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more
      (Finset.univ.erase site) unaffected nodeEq four k j kj (fun _ => ⟨legal₁, legal₂⟩) small Cx
      radiusBound (fun free => (free.1 external).1) ?_
    intro scalar parent nonzero
    obtain ⟨z, member, read, pieceAt⟩ := pieceRead k scalar parent nonzero
    show _ ∨ _ ∨ _
    refine Or.inr (Or.inl ?_)
    rw [pieceAt, slotK, isolated_free_phaseB R.data R.wf (Finset.univ.erase site) unaffected,
      isolatedFreeEdgeB_portEdge R.data R.wf _ unaffected, decoded, read e, read P']
    exact near z member
  · -- the end-pair branch
    obtain ⟨ki, slotI⟩ := slotOf Pi atI
    obtain ⟨kj, slotJ⟩ := slotOf Pj atJ
    have kDifferent : ki ≠ kj := by
      intro same
      rw [same] at slotI
      exact different (slotI.symm.trans slotJ)
    have legal : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
        ({ki, kj} : Finset (Fin 4)) ≠ {0, 2} ∧ ({ki, kj} : Finset (Fin 4)) ≠ {1, 3} := by
      intro kindO
      by_contra illegal
      have serial := serialSlots_of_illegal kDifferent illegal
      have pieceSerial := slots_serial four.schedule four.presentations four.one serial
      have decodedSerial := decodePort_serial R.data R.wf site _ _ pieceSerial.2.1 pieceSerial.2.2
      rw [slotI, slotJ] at decodedSerial
      apply nonserial _ decodedSerial
      have kind := generalCutOutput_atomKind R.data R.wf (Finset.univ.erase site) false
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))
      have atomSite : (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase site) false
          (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).val = site := by
        have outside := of_decide_eq_false (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase site) false
            (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).property
        by_contra notSite
        exact outside (Finset.mem_erase.mpr ⟨notSite, Finset.mem_univ _⟩)
      rw [kindO, atomSite] at kind
      exact kind.symm
    refine uniform_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more
      (Finset.univ.erase site) unaffected nodeEq four ki kj kDifferent legal small Cx
      radiusBound (fun _ => 0) ?_
    intro scalar parent nonzero
    obtain ⟨z, member, read, pieceI⟩ := pieceRead ki scalar parent nonzero
    obtain ⟨-, -, -, pieceJ⟩ := pieceRead kj scalar parent nonzero
    show _ ∨ _ ∨ _
    rw [pieceI, pieceJ, slotI, slotJ, read Pi, read Pj]
    rcases near with velocity | position
    · exact Or.inr (Or.inr (velocity z member))
    · exact Or.inl (position z member)

/-- The good `{4}` transfer at the isolated node of a selection equal to
`univ.erase site`. -/
private theorem uniform_goodFour_selection_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selEq : selection = Finset.univ.erase site)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (one : (prefixPieceB output leaf select noTwo n selection).incidence.atomCount = 1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (branch : (∃ (P' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P' ≠
          site ∧
        ∃ e : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom e =
            site ∧
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port e))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P'))) ∨
      ∃ Pi Pj : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pi =
            site ∧
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pj =
            site ∧ Pi ≠ Pj ∧
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
              site = .O →
            ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.SerialPortsAt Pi Pj) ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)))) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  subst selEq
  exact uniform_goodFour_site_transferB p hd two f0 finite output leaf select noTwo choices orientations
    schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before highest T horizon
    Bq BqNonnegative solutionBound alpha Cv n more site unaffected nodeEq one small Cx radiusBound
    branch

/-- **A good `{4}` through a non-link branch of Definition 9.4(3e), uniformly in
the weight** (the weighted form of `goodFour_near_transferB`: the external
position condition or a near end pair, the same slot identification; the
support reads only the unweighted lift): the isolated node of the block
transfers every measurable weight `H ≤ 1` with the good `{4}` cost. -/
theorem uniform_goodFour_near_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) (near : BlockFourNearB output leaf B)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨unaffected, nodeEq, atomsRead⟩ := actual_prefix_node_isolatedB output leaf select noTwo
    n more B block isolated
  obtain ⟨X, lookup, a, atomsX, nearBranch⟩ := near
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
  have atomsA : B.atoms = {a} := blockAtoms.trans atomsX
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have aMem : a ∈ B.atoms := by
    rw [atomsA]
    exact Finset.mem_singleton_self _
  obtain ⟨site, siteEq⟩ := (image a).mp (Finset.mem_union_left _ aMem)
  have selEq : Finset.univ.filter (fun x =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom x ∉ B.atoms) =
      Finset.univ.erase site := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, atomsA,
      Finset.mem_singleton, ← siteEq]
    exact (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom.injective.ne_iff
  have one : (prefixPieceB output leaf select noTwo n (Finset.univ.filter (fun x =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom x ∉
        B.atoms))).incidence.atomCount = 1 := by
    have card := congrArg Finset.card atomsRead
    have single : B.atoms.card = 1 := by rw [atomsA, Finset.card_singleton]
    rw [Finset.card_map, Finset.card_map, Finset.card_univ, single] at card
    simpa only [Identity.card] using card
  -- the remainder ports of the target ports
  obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
  have portAt : ∀ e : (output.word.target leaf.1).incidence.Port,
      (output.word.target leaf.1).incidence.portAtom e = a →
      ∃ P, (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P = e ∧
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P =
          site := fun e eAt =>
    prefix_port_of_target output leaf select noTwo n bound site e (by rw [eAt, siteEq])
  refine uniform_goodFour_selection_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site _ selEq unaffected nodeEq
    one small Cx radiusBound ?_
  rcases nearBranch with ⟨n', e', live, e, -, eAt, positionsNear⟩ | ⟨ei, ej, endPair, pairNear⟩
  · -- the external position condition
    left
    obtain ⟨Y, earlierY, n'In, e'At, -⟩ := live
    have n'Rest : n' ∈ rest := by
      rw [restEq]
      exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
        Y earlierY n'In
    obtain ⟨y, hy⟩ := (image n').mp (Finset.mem_union_right _ n'Rest)
    have yNe : y ≠ site := by
      intro same
      subst same
      have siteMem : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom y ∈
          B.atoms := by
        rw [siteEq]
        exact aMem
      exact Finset.disjoint_left.mp disjoint siteMem (hy ▸ n'Rest)
    obtain ⟨P', hP', atP'⟩ := prefix_port_of_target output leaf select noTwo n bound y e'
      (by rw [e'At, hy])
    obtain ⟨Pe, hPe, atPe⟩ := portAt e eAt
    exact ⟨P', by rw [atP']; exact yNe, Pe, atPe, by rw [hPe, hP']; exact positionsNear⟩
  · -- the end pair
    right
    obtain ⟨atI, atJ, different, -, -, nonserial⟩ := endPair
    obtain ⟨Pi, hPi, atPi⟩ := portAt ei atI
    obtain ⟨Pj, hPj, atPj⟩ := portAt ej atJ
    refine ⟨Pi, Pj, atPi, atPj, fun same => different (by rw [← hPi, ← hPj, same]), ?_, ?_⟩
    · intro kindO serial
      have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
        rw [← siteEq, ← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atomKind]
        exact kindO
      have targetSerial := (faithful Pi Pj).mp serial
      rw [hPi, hPj] at targetSerial
      exact nonserial targetKind targetSerial
    · rw [hPi, hPj]
      exact pairNear

/-- **The classification of Definition 9.4(3e) at an isolated `{4}` block.** A
good `{4}` block without an initial-gain mark and without an end-pair or an
external link has a non-link branch (`BlockFourNearB`). -/
theorem blockFourNearB_of_goodB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (B : BlockB (output.word.target leaf.1).incidence)
    (four : BlockFourB output leaf B) (good : BlockGoodB output leaf B)
    (notGain : ¬ BlockGainMarkedB output leaf B) (noEndPair : ¬ BlockEndPairLinkB output leaf B)
    (noExternal : ¬ BlockFourExternalLinkB output leaf B) :
    BlockFourNearB output leaf B := by
  obtain ⟨X, lookup, fourX⟩ := four
  obtain ⟨X', lookup', goodX⟩ := good
  have same : X' = X := Option.some.inj (lookup'.symm.trans lookup)
  rw [same] at goodX
  have old : (goodnessContext input output.word leaf).IsGood
      ((outputMolecule output.word leaf).take B.source) X := by
    rcases goodX with old | ⟨-, marked⟩
    · exact old
    · exact absurd ⟨X, lookup, marked⟩ notGain
  have fourCopy := fourX
  obtain ⟨a₀, atoms₀, -⟩ := fourCopy
  have goodFour : (goodnessContext input output.word leaf).IsGoodFour
      ((outputMolecule output.word leaf).take B.source) X := by
    rcases old with goodThree | pairA | pairB | fortyFour | goodFour
    · exact (not_isFour_of_isThreeB goodThree.1 fourX).elim
    · obtain ⟨-, n1, n2, different, pair, -⟩ := pairA
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · obtain ⟨-, n1, n2, different, pair, -⟩ := pairB
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · obtain ⟨-, n1, n2, different, pair, -⟩ := fortyFour
      exact (singleton_ne_pairB atoms₀ different pair).elim
    · exact goodFour
  obtain ⟨-, a, atomsA, branch⟩ := goodFour
  rcases branch with ⟨n', e', live, e, eFree, eAt, near | link⟩ |
    ⟨ei, ej, endPair, velocity | position | link⟩
  · exact ⟨X, lookup, a, atomsA, Or.inl ⟨n', e', live, e, eFree, eAt, near⟩⟩
  · exact absurd ⟨e, e', ⟨X, lookup, a, atomsA, ⟨n', live⟩, eFree, eAt⟩, link⟩ noExternal
  · exact ⟨X, lookup, a, atomsA, Or.inr ⟨ei, ej, endPair, Or.inl velocity⟩⟩
  · exact ⟨X, lookup, a, atomsA, Or.inr ⟨ei, ej, endPair, Or.inr position⟩⟩
  · exact absurd ⟨ei, ej, ⟨X, lookup, a, atomsA, endPair⟩, link⟩ noEndPair

/-- **The named input `GoodFourOtherUniformTransfersB` of the link-weighted
dispatch, derived**, under `ε ≤ exp (-goodFourThreshold d τ)` and the radius
bound. -/
theorem goodFourOtherUniformTransfersB_derived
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
    (Cv Cx : ℝ)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    GoodFourOtherUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv Cx := by
  intro alpha choices orientations schedule theta n more B block isolated four good notGain
    noEndPair noExternal
  exact uniform_goodFour_near_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more B block isolated
    (blockFourNearB_of_goodB p output leaf B four good notGain noEndPair noExternal) small Cx
    radiusBound

end GoodFour

/-! ## The two slot inputs of the links -/

section Slots

open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open Section92ActualGoodThreeEventChart
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualGoodFourTransferB

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The chart premise of an external link of a `{3}`, derived**:
`ThreeExternalSlotsB` is `three_external_slots_derivedB`. -/
theorem threeExternalSlotsB_derived (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ThreeExternalSlotsB p output leaf select noTwo :=
  three_external_slots_derivedB output leaf select noTwo

/-- The near transfer of a link at the isolated node of `univ.erase site`, for
a port `P₁` of the site and a second port `P₂` that is either another port of
the site (different, not serial at an O site) or a port of another atom. -/
private theorem four_link_near_site_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        (Finset.univ.erase site)))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept _ (.isolated (Finset.univ.erase site) unaffected))
    (one : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomCount =
      1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
    (at₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₁ =
      site)
    (second : ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom
          P₂ = site ∧ P₁ ≠ P₂ ∧
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
            site = .O →
          ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SerialPortsAt
            P₁ P₂)) ∨
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₂ ≠
        site)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₂)) original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₂)) original)
      n more (goodFourCostB d p.epsilon Cx Cv) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let pieceWf := generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase site) false
  let four : FourShapeB (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)) :=
    ⟨canonicalSchedule pieceWf, canonicalFamily pieceWf, one⟩
  -- the slot of a port of the site, and the target edge it reads
  have slotOf : ∀ P : R.data.incidence.Port, R.data.incidence.portAtom P = site →
      ∃ k, decodePort R.data R.wf site false
          (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
            (0 : Fin 1)))) .bottom k) = P ∧
        prefixPieceTargetEdgeB output leaf select noTwo n (Finset.univ.erase site) unaffected
            (four.slot k) =
          actualBuildPrefixOriginalEdgeB output leaf select noTwo n
            (R.data.incidence.portEdge P) := by
    intro P atSite
    obtain ⟨qP, decoded⟩ := exists_decodePort_of_site R.data R.wf site P atSite
    obtain ⟨k, slot⟩ := exists_slot_of_port four.schedule four.presentations four.one qP
    refine ⟨k, by rw [slot]; exact decoded, ?_⟩
    have slotEq : four.slot k =
        (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.portEdge
          (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
            (0 : Fin 1)))) .bottom k) :=
      slotEdge_eq_portEdge four.schedule four.presentations four.one k
    unfold prefixPieceTargetEdgeB
    rw [slotEq, isolatedPieceEdgeB_portEdge R.data R.wf _ unaffected, slot]
    change actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        (R.data.incidence.portEdge (decodePort R.data R.wf site false qP)) = _
    rw [decoded]
  obtain ⟨k, slotK, edge₁⟩ := slotOf P₁ at₁
  rcases second with ⟨at₂, distinct, nonserial⟩ | away
  · -- the end pair: two legal slots of the piece
    obtain ⟨j, slotJ, edge₂⟩ := slotOf P₂ at₂
    have kj : k ≠ j := by
      intro same
      rw [same] at slotK
      exact distinct (slotK.symm.trans slotJ)
    have legal : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
        ({k, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({k, j} : Finset (Fin 4)) ≠ {1, 3} := by
      intro kindO
      by_contra illegal
      have serial := serialSlots_of_illegal kj illegal
      have pieceSerial := slots_serial four.schedule four.presentations four.one serial
      have decodedSerial := decodePort_serial R.data R.wf site _ _ pieceSerial.2.1 pieceSerial.2.2
      rw [slotK, slotJ] at decodedSerial
      apply nonserial _ decodedSerial
      have kind := generalCutOutput_atomKind R.data R.wf (Finset.univ.erase site) false
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))
      have atomSite : (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase site) false
          (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).val = site := by
        have outside := of_decide_eq_false (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase site) false
            (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).property
        by_contra notSite
        exact outside (Finset.mem_erase.mpr ⟨notSite, Finset.mem_univ _⟩)
      rw [kindO, atomSite] at kind
      exact kind.symm
    have transfer := weighted_four_near_pair_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne n
      more (Finset.univ.erase site) unaffected nodeEq four k j kj legal small Cx radiusBound
    rw [edge₁, edge₂] at transfer
    exact transfer
  · -- the external pair: a port of the free output of the node
    obtain ⟨j, kj, legal₁, legal₂⟩ := exists_legal_partner k
    obtain ⟨q₂, hq₂⟩ := exists_decodePort_free_of_ne_site R.data R.wf site P₂ away
    have transfer := weighted_four_near_external_transferB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q
      ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
      n more (Finset.univ.erase site) unaffected nodeEq four k j kj (fun _ => ⟨legal₁, legal₂⟩)
      small Cx radiusBound
      ((generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence.portEdge q₂)
    have edge₂ : actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        (isolatedFreeEdgeB R.data R.wf (Finset.univ.erase site) unaffected
          ((generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence.portEdge
            q₂)) =
        actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          (R.data.incidence.portEdge P₂) := by
      rw [isolatedFreeEdgeB_portEdge R.data R.wf _ unaffected]
      change actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          (R.data.incidence.portEdge (decodePort R.data R.wf site true q₂)) = _
      rw [hq₂]
    rw [edge₁, edge₂] at transfer
    exact transfer

/-- The near transfer of a link at the isolated node of a selection equal to
`univ.erase site`. -/
private theorem four_link_near_selection_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selEq : selection = Finset.univ.erase site)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (one : (prefixPieceB output leaf select noTwo n selection).incidence.atomCount = 1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
    (at₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₁ =
      site)
    (second : ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom
          P₂ = site ∧ P₁ ≠ P₂ ∧
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
            site = .O →
          ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SerialPortsAt
            P₁ P₂)) ∨
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₂ ≠
        site)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₂)) original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₂)) original)
      n more (goodFourCostB d p.epsilon Cx Cv) := by
  subst selEq
  exact four_link_near_site_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site unaffected nodeEq one
    small Cx radiusBound P₁ P₂ at₁ second H measurableH weightOne

/-- **The near transfer of a link of a `{4}`, derived** (the named input
`FourLinkNearTransfersB` of the link-weighted dispatch): at the isolated node of
a `{4}` block `{a}`, the two witness ports of an end pair (two different ports
of `a`, not serial at an O atom) or of an external pair (a port of `a` and a
port of an earlier component, still free) are, at the node, two slots of the
one-atom piece, resp. a slot and a port of the free output; the near
transfers are `weighted_four_near_pair_transferB` and
`weighted_four_near_external_transferB`, under `ε ≤ exp (-goodFourThreshold d τ)`
and the radius bound. -/
theorem fourLinkNearTransfersB_derived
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
    (Cv Cx : ℝ)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    FourLinkNearTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv Cx := by
  intro alpha choices orientations schedule theta n more B block isolated four e e' ports P₁ P₂ hP₁
    hP₂ H measurableH weightOne
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨unaffected, nodeEq, one⟩ := isolated_four_block_oneB p output leaf select noTwo n more B
    block isolated four
  obtain ⟨X, lookup, fourX⟩ := four
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
  obtain ⟨a, atomsXa, -⟩ := fourX
  have atomsA : B.atoms = {a} := blockAtoms.trans atomsXa
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have aMem : a ∈ B.atoms := by
    rw [atomsA]
    exact Finset.mem_singleton_self _
  obtain ⟨site, siteEq⟩ := (image a).mp (Finset.mem_union_left _ aMem)
  have selEq : Finset.univ.filter (fun x =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom x ∉ B.atoms) =
      Finset.univ.erase site := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, atomsA,
      Finset.mem_singleton, ← siteEq]
    exact (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom.injective.ne_iff
  -- a remainder port reading a target port of `a` is a port of the site
  have atOf : ∀ (P : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
      (f : (output.word.target leaf.1).incidence.Port),
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P = f →
      (output.word.target leaf.1).incidence.portAtom f = a →
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P =
        site := by
    intro P f hP fAt
    apply (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom.injective
    rw [(actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom P, hP, fAt, siteEq]
  have witness : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom
        P₁ = site ∧
      (((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom
          P₂ = site ∧ P₁ ≠ P₂ ∧
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
            site = .O →
          ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SerialPortsAt
            P₁ P₂)) ∨
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₂ ≠
        site) := by
    rcases ports with ⟨X', lookup', a', atomsA', endPair⟩ |
      ⟨X', lookup', a', atomsA', ⟨n', Y, earlierY, n'In, e'At, -⟩, -, eAt⟩
    · have sameX : X' = X := Option.some.inj (lookup'.symm.trans lookup)
      rw [sameX] at atomsA' endPair
      have sameA : a' = a := Finset.singleton_injective (atomsA'.symm.trans atomsXa)
      rw [sameA] at endPair
      obtain ⟨ati, atj, different, -, -, nonserial⟩ := endPair
      refine ⟨atOf P₁ e hP₁ ati, Or.inl ⟨atOf P₂ e' hP₂ atj,
        fun same => different (by rw [← hP₁, ← hP₂, same]), ?_⟩⟩
      intro kindO serial
      obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
      have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
        rw [← siteEq, ← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atomKind]
        exact kindO
      have targetSerial := (faithful P₁ P₂).mp serial
      rw [hP₁, hP₂] at targetSerial
      exact nonserial targetKind targetSerial
    · have sameX : X' = X := Option.some.inj (lookup'.symm.trans lookup)
      rw [sameX] at atomsA'
      have sameA : a' = a := Finset.singleton_injective (atomsA'.symm.trans atomsXa)
      rw [sameA] at eAt
      refine ⟨atOf P₁ e hP₁ eAt, Or.inr fun at₂ => ?_⟩
      have n'Rest : n' ∈ rest := by
        rw [restEq]
        exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B
          block Y earlierY n'In
      have n'Eq : n' = a := by
        rw [← e'At, ← hP₂, ← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom P₂,
          at₂, siteEq]
      exact Finset.disjoint_left.mp disjoint aMem (n'Eq ▸ n'Rest)
  exact four_link_near_selection_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site _ selEq unaffected nodeEq
    one small Cx radiusBound P₁ P₂ witness.1 witness.2 H measurableH weightOne

end Slots

end

end Boltzmann.Estimates.Section92ActualLinkUniformInputsB
