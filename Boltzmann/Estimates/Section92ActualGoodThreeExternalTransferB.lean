module

public import Boltzmann.Estimates.Section92ActualEventDispatchB
public import Boltzmann.Estimates.Section92ActualPrefixPortIdentificationB

/-!
# The external position branch of a good `{3}` at the fold's `{3}` node

Locked arXiv:2408.07818v3: Definition 9.4(3a)(i), (9.46) (printed
pp. 83–84); Proposition 9.2(1), (9.14)–(9.15) (pp. 77–78); the fold
(9.74)–(9.80) with the local bounds (9.78) (pp. 88–89).

A good `{3}` component `{a}` with fixed end `e₁` through the external
position condition of Definition 9.4(3a)(i): a free end `e` at `a` (not
serial with `e₁` when `a` is an O atom) and a free end or bond `e′` at an
atom `n′` of a component listed before it, with `|x_e − x_e′| ≤ ε^{1−υ}`
throughout the restriction (`BlockExternalNearB`).

* `goodThree_external_transferB`: the node peeling the block transfers with
  the good `{3}` rate `C ε^υ |log ε|^(d Cv + 1) (1 + τ)`. The port of `e` at
  the node's site lies on a segment that is not broken in the component
  (`not_dead_of_free`), hence intact in the remainder and untouched by the
  node's cut; so it is neither the fixed slot of the node's chart nor serial
  with it (`ne_cSlotPort_zero_of_intact`, `oSlotPort_zero_of_intact`). The
  atom `n′` is still free after the node and the port of `e′` is a port of
  the node's free output. The parent event is `externalPositionEvent`, its
  mass bound `canonicalEventMass_external_le` (C) and
  `normalThreeEventMass_external_le` (O).
* `GoodThreeLinkTransfersB` and `goodThreeTransfersB_of_linkTransfersB`: the
  named input `GoodThreeTransfersB` of `Section92ActualEventDispatchB`
  follows from the same transfers restricted to the blocks that are good
  only through an initial link (no `TimesNear`, gain mark, end pair or
  external position).

Nonclaims: the initial-link branches `(e, e′) ∈ L`, `(ei, ej) ∈ L` of
(3a) are not treated (they need the initial-link factor of the integrand);
no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodThreeExternalTransferB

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
open scoped ENNReal

noncomputable section

/-! ## The external position branch -/

section Branch

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The external position branch of Definition 9.4(3a)(i)** holds for the
component `{a}` of the block: with its fixed end `e₁`, a free end `e` at `a`
(not serial with `e₁` at an O atom) is within `ε^{1−υ}` of a free end or bond
`e′` at an atom of a component listed before it, throughout the
restriction. -/
def BlockExternalNearB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧ ∃ e1 : (output.word.target leaf.1).incidence.Port,
      X.IsFixedPort e1 ∧ (output.word.target leaf.1).incidence.portAtom e1 = a ∧
      ∃ (n' : (output.word.target leaf.1).incidence.Atom)
        (e' : (output.word.target leaf.1).incidence.Port),
        RawIncidence.GoodnessContext.EarlierLivePort
          ((outputMolecule output.word leaf).take B.source) n' e' ∧
        ∃ e : (output.word.target leaf.1).incidence.Port, X.IsFreePort e ∧
          (output.word.target leaf.1).incidence.portAtom e = a ∧
          ((output.word.target leaf.1).incidence.atomKind a = .O →
            ¬ (output.word.target leaf.1).incidence.SerialPortsAt e e1) ∧
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge e)
            ((output.word.target leaf.1).incidence.portEdge e')

end Branch

section Transfer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A good `{3}` through the external position condition (Definition
9.4(3a)(i)).** At an index whose block is an unselected `{3}` block of a
`{3}` component `{a}` with the external position condition, the node
transfers with the good `{3}` rate `C ε^υ |log ε|^(d Cv + 1) (1 + τ)`. -/
theorem goodThree_external_transferB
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
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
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
  exact actual_prefix_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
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

end Transfer

/-! ## The named input of the dispatch, reduced to the initial-link branches -/

section Reduction

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Named transfer: a good `{3}` only through an initial link** (Definition
9.4(3a), `(e, e′) ∈ L` or `(ei, ej) ∈ L`): the transfers of
`GoodThreeTransfersB` at the blocks that carry neither the `TimesNear`
window, an initial-gain mark, a near end pair, nor the external position
condition. -/
def GoodThreeLinkTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv : ℝ) : Prop :=
  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    B.tag = .three → B.select = false → ¬ BlockThirtyThreeAB output leaf B →
    BlockGoodB output leaf B → ¬ BlockTimesNearB output leaf B →
    ¬ BlockGainMarkedB output leaf B → ¬ BlockPairNearB output leaf B →
    ¬ BlockExternalNearB output leaf B →
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma)

/-- **The named input `GoodThreeTransfersB` from the initial-link branches.**
The external position branch is derived (`goodThree_external_transferB`, its
rate is at most `goodThreeOtherCostB`); the remaining good `{3}` blocks are
good only through an initial link. -/
theorem goodThreeTransfersB_of_linkTransfersB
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
    (Cv : ℝ) (CvNonneg : 0 ≤ Cv) (small : p.epsilon ≤ 1 / 4)
    (links : GoodThreeLinkTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv) :
    GoodThreeTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv := by
  intro alpha choices orientations schedule theta n more B block three unselected notPair good
    notNear notGain notPairNear
  by_cases external : BlockExternalNearB output leaf B
  · exact PrefixNodeTransferB.mono p hd two f0 finite
      (goodThree_external_transferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg small n more B block
        three unselected notPair external)
      le_self_add (ENNReal.add_ne_top.mpr ⟨goodThreeRateB_ne_top _ _ _ _,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (collisionLocalizationMass_ne_top gammaPositive))⟩)
  · exact links alpha choices orientations schedule theta n more B block three unselected
      notPair good notNear notGain notPairNear external

end Reduction

end

end Boltzmann.Estimates.Section92ActualGoodThreeExternalTransferB
