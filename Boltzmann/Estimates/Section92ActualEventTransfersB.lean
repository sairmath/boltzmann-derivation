module

public import Boltzmann.Estimates.Section92ActualEventFoldB
public import Boltzmann.Estimates.Section92ActualPrefixRestrictionSupportB

/-!
# Event node transfers of the extended fold

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) and the local bounds
(9.78) (printed pp. 88–89), Propositions 9.1–9.3 (pp. 75–83), Definition 9.4
(printed p. 76 and pp. 83–84).

The (9.78) gains of the good components enter the extended fold
(`Section92ActualEventFoldB`) as further instances of
`PrefixNodeTransferB … n more c`: the inventory of the SAME actual prefix
current at `n`, with any finite constant `C`, gives the inventory at `n + 1`
with `c * C`. Each transfer below reads the node from the actual prefix
(`actual_build_prefix_headB`, `actual_prefix_step_readbackB`), takes the
standard support facts of the lift (regular contact, joint measurability)
from `actual_prefix_transfer_of_node_stepB`, and at the one node integrates
with a smaller event instead of the layer window or the full isolated mass.

* Item 1, `actual_prefix_kept_three_window_transferB`: at a kept `{3}` node
  at `site` (`KeptThreeNodeAt (actualPrefixNodeB …) site`, normal C at
  `site` or normal O with deleted site `site`), for a window
  `Ioo (lower f) (lower f + width)` whose position may depend on the free
  reading `f` of the parent, and the support statement "the prefix lift is
  nonzero ⇒ the site clock lies in the window of the parent's free reading",
  the cost is `width · collisionLocalizationMass γ d`. The published one-node
  steps (HUB's canonical C step, NATIVE's sharp O step) are pointwise in the
  free state, so they are applied fiberwise with the window of that fiber
  (`kept_c_window_inventory_at_costB`, `kept_three_window_inventory_at_costB`),
  through the same stand-in head as `kept_gaussian_inventory_at_costB`.
* Item 2, `actual_prefix_kept_three_timesNear_transferB`: a `TimesNear site
  earlier` of the goodness restriction, `earlier` an atom of the free
  remainder after the node: window `(t_earlier − 2ε^υ, t_earlier + 2ε^υ)`,
  cost `4ε^υ · collisionLocalizationMass γ d`, support derived
  (`covered_speed_gaussian_actual_prefix_timesNearB`).
* Item 3, `actual_prefix_kept_three_constant_window_transferB` and
  `actual_prefix_kept_three_near_window_transferB`: a window fixed in
  advance, `Ioo a b` or `(c − ε^υ, c + ε^υ)`, with its support statement as
  the premise `window`; cost `(b − a)`, respectively `2ε^υ`, times
  `collisionLocalizationMass γ d`.
* Item 4, `actual_prefix_isolated_event_transferB`: at the kept isolated node
  of `selection` (`nodeEq`), for measurable events `E f` on the piece's
  all-edge variables (possibly depending on the free reading `f`), the
  support statement "the prefix lift is nonzero ⇒ the piece reading
  `ThirtyThreeB.leafReader` of the parent lies in `E` of its free reading",
  and the normalized mass bound `ofReal(ε-factor of B) · κ(E f) ≤ ofReal m` of
  the fold's isolated kernel `κ = isolatedKernel B` at every boundary, the
  cost is `m`. The default isolated step pays the piece's bottom positions by
  the box volume and its bottom velocities by `gaussianMass γ d`, and drops
  the speed factors of the piece's atoms (each at least one) from the unpaid
  product. The event step (`isolated_event_inventory_at_costB`) uses the
  exact energy split of the isolated cut, drops the piece's Gaussian
  (`exp(-γ E_B) ≤ 1`) and the piece's speed factors, and charges the
  UNWEIGHTED kernel mass of the event; so the event must contain the piece's
  box. No weighted kernel is needed.

Every cost depends only on `γ`, `d`, `ε`, the window width or the mass `m`;
none depends on the lattice label `alpha`, the choices, orientations,
schedule or angles, which enter `PrefixNodeTransferB` only as parameters.
The instantiation with the isolated `{4}`/`{44}` event masses is in
`Section92ActualIsolatedEventTransfersB`.

## Nonclaims

No goodness classification of the actual node is derived: the node kind
enters as the node equation (`KeptThreeNodeAt`, `nodeEq`), which the caller
obtains by case analysis of `ActualPrefixNodeCasesB` and of the kept step.
The support of the constant window (item 3) and of a general window or event
is a premise of the stated "lift nonzero ⇒" form. No whole (9.78) rate, no
(9.54) absorption and no Proposition 9.7 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEventTransfersB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open GeneralCutRawStateRecovery
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualSelectedAtomsB
open Section92ActualWordPairingB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualPrefixRestrictionSupportB
open scoped ENNReal

noncomputable section

/-! ## The kept `{3}` step with a window read at the free state -/

section KeptWindow

open ActualNormalThreeAngularChart Section92ActualCanonicalCThreeNativeEvent

variable {target : MoleculeData} {dimension : ℕ}

private theorem left_nonzero {x w : ℝ≥0∞} (nonzero : x * w ≠ 0) : x ≠ 0 :=
  fun zero => nonzero (by rw [zero, zero_mul])

/-- A window `Ioo lower (lower + width)` has Lebesgue measure `width`,
whatever its position. -/
theorem volume_window (lower width : ℝ) :
    volume (Set.Ioo lower (lower + width)) = ENNReal.ofReal width := by
  rw [Real.volume_Ioo, add_sub_cancel_left]

/-- **A kept normal C `{3}` node with a window read at the free state.** The
site clock of every parent on the support of the current lies in the window
`Ioo (lower f) (lower f + width)`, where `f` is the free reading of the
parent. The published canonical C step, applied fiberwise at the free state
`f`, pays `width · collisionLocalizationMass γ d`. -/
theorem kept_c_window_inventory_at_costB (R : FreeRemainder target)
    (site : R.data.incidence.Atom) (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (lower : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence → ℝ) (width : ℝ)
    (window : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 site ∈ Set.Ioo
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
          dimension parent))
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
          dimension parent) + width))
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R (Finset.univ.erase site)
        (.normalC site kind shape geometry) next epsilon) gamma G
      (ENNReal.ofReal width * collisionLocalizationMass gamma dimension * C) := by
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (collisionLocalizationMass_ne_top gammaPositive)) previous.1, ?_⟩
  intro scalar state
  let S := Finset.univ.erase site
  let step : KeptStep R.data R.wf S := .normalC site kind shape geometry
  let stand := standKept R S step next current
  have standMeasurable := standKept_jointMeasurable R S step next current measurableCurrent
  have standSupported : ∀ scalar parent,
      stand.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon :=
    fun scalar parent nonzero => supported scalar parent (left_nonzero nonzero)
  have standPrevious := standKept_previous R S step next current epsilon gamma C G
    supported previous.2
  apply stand_readback R S next state
  rw [← standKept_after_lift R S step next current epsilon]
  let U := fun parent => stand.lift (fun _ original => G original) scalar parent
  have measurableU : Measurable U :=
    (standMeasurable (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks : ∀ child, U (recoverOriginalCutPair R.data R.wf S dimension (state, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo (lower state) (lower state + width) := by
    intro child nonzero atom
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time
      R.data R.wf S (state, child) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf site atom] at sameClock
    have freeRead : ActualNativeKeptFreeReadback.freeReader R.data R.wf S dimension
        (recoverOriginalCutPair R.data R.wf S dimension (state, child)) = state :=
      ActualNativeKeptFreeReadback.freeReader_recover_of_full R.data R.wf S dimension R.full
        (state, child)
    have inside := window scalar _ (left_nonzero nonzero)
    rw [freeRead] at inside
    exact sameClock ▸ inside
  have estimate := canonical_kept_gaussian_inventory_step (data := R.data) (wf := R.wf)
    (site := site) positiveDimension R.full kind shape geometry (leafTail R S).1 (leafTail R S).2
      epsilon gamma (lower state) (lower state + width) positive gammaPositive C previous.1 state U
        measurableU (standSupported scalar) (standPrevious scalar) clocks
  rw [volume_window] at estimate
  refine estimate.1.trans_eq ?_
  simp only [div_eq_mul_inv]
  ac_rfl

/-- **A kept normal O `{3}` node with a window read at the free state**, as
`kept_c_window_inventory_at_costB` through NATIVE's sharp O step. -/
theorem kept_three_window_inventory_at_costB (R : FreeRemainder target) {child : MoleculeData}
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (lower : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence → ℝ) (width : ℝ)
    (window : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension parent))
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension parent) + width))
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R (Finset.univ.erase deletion.site.atom)
        (.normalThree deletion shape) next epsilon) gamma G
      (ENNReal.ofReal width * collisionLocalizationMass gamma dimension * C) := by
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (collisionLocalizationMass_ne_top gammaPositive)) previous.1, ?_⟩
  intro scalar state
  let S := Finset.univ.erase deletion.site.atom
  let step : KeptStep R.data R.wf S := .normalThree deletion shape
  let stand := standKept R S step next current
  have standMeasurable := standKept_jointMeasurable R S step next current measurableCurrent
  have standSupported : ∀ scalar parent,
      stand.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon :=
    fun scalar parent nonzero => supported scalar parent (left_nonzero nonzero)
  have standPrevious := standKept_previous R S step next current epsilon gamma C G
    supported previous.2
  apply stand_readback R S next state
  rw [← standKept_after_lift R S step next current epsilon]
  let U := fun parent => stand.lift (fun _ original => G original) scalar parent
  have measurableU : Measurable U :=
    (standMeasurable (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks : ∀ fixedState, U (recoverOriginalCutPair R.data R.wf S dimension
      (state, fixedState)) ≠ 0 →
      ∀ atom, fixedState.2 atom ∈ Set.Ioo (lower state) (lower state + width) := by
    intro fixedState nonzero atom
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time
      R.data R.wf S (state, fixedState) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf deletion.site.atom atom]
      at sameClock
    have freeRead : ActualNativeKeptFreeReadback.freeReader R.data R.wf S dimension
        (recoverOriginalCutPair R.data R.wf S dimension (state, fixedState)) = state :=
      ActualNativeKeptFreeReadback.freeReader_recover_of_full R.data R.wf S dimension R.full
        (state, fixedState)
    have inside := window scalar _ (left_nonzero nonzero)
    rw [freeRead] at inside
    exact sameClock ▸ inside
  have estimate :=
    Section92ActualOriginalNormalThreeGaussianInventory.normal_three_gaussian_inventory_step
      deletion R.full shape (leafTail R S).1 (leafTail R S).2 positiveDimension epsilon gamma
        (lower state) (lower state + width) positive gammaPositive C previous.1 state U
          measurableU (standSupported scalar) (standPrevious scalar) clocks
  rw [volume_window] at estimate
  refine estimate.1.trans_eq ?_
  simp only [div_eq_mul_inv]
  ac_rfl

end KeptWindow

/-! ## The node readback of a known kept node -/

section KeptReadback

variable {target : MoleculeData} {dimension : ℕ}

/-- Two kept nodes agree only with the same selection and the same step. -/
theorem peelNodeB_ofKept_injective {M : MoleculeData} {wf : M.WellFormed}
    {selection selection' : Finset M.incidence.Atom}
    {step : KeptStep M wf selection} {step' : KeptStep M wf selection'}
    (same : PeelNodeB.ofKept selection step = PeelNodeB.ofKept selection' step') :
    selection = selection' ∧ HEq step step' := by
  have sameSelection : selection = selection' := congrArg PeelNodeB.selection same
  subst sameSelection
  refine ⟨rfl, heq_of_eq ?_⟩
  have nodes := eq_of_heq (PeelNodeB.mk.inj same).2
  have atLeaf := congrFun (congrFun nodes (ActualProfileCutTree.CutTree.leaf _ _))
    (CoSpineB.leaf _ _)
  cases atLeaf
  rfl

private theorem kept_after_heq_aux (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine) (epsilon : ℝ)
    (selection' : Finset R.data.incidence.Atom) (step' : KeptStep R.data R.wf selection')
    (same : PeelNodeB.ofKept selection step = PeelNodeB.ofKept selection' step')
    (next' : CoSpineBOn (R.peel selection').data (R.peel selection').wf)
    (head' : CPSAtB dimension R
      ⟨.cut selection' next'.1 (.leaf _ _), .kept selection' step' next'.1 next'.2⟩)
    (nextRead : HEq next' next) (headRead : HEq head' current)
    (afterRead : HEq after (head'.afterKept R selection' step' next' epsilon)) :
    HEq after (current.afterKept R selection step next epsilon) := by
  obtain ⟨sameSelection, sameStep⟩ := peelNodeB_ofKept_injective same
  subst sameSelection
  cases eq_of_heq sameStep
  cases eq_of_heq nextRead
  cases eq_of_heq headRead
  exact afterRead

/-- **The readback of an actual node that is a given kept node**: the next
current is the literal `afterKept` of the SAME current. -/
theorem kept_after_heq_of_readbackB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine) (epsilon : ℝ)
    (readback : AfterActualNodeReadbackB R (PeelNodeB.ofKept selection step) next epsilon
      current after) :
    HEq after (current.afterKept R selection step next epsilon) := by
  unfold AfterActualNodeReadbackB at readback
  rcases readback with kept | ⟨notKept, _⟩ | ⟨notKept, _⟩ | ⟨notKept, _⟩
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact kept_after_heq_aux R selection step next current after epsilon _ _ nodeEq next' head'
      nextRead headRead afterRead
  · exact absurd ⟨selection, step, rfl⟩ notKept
  · exact absurd ⟨selection, step, rfl⟩ notKept
  · exact absurd ⟨selection, step, rfl⟩ notKept

end KeptReadback

/-! ## The isolated step with an event -/

section IsolatedEvent

open MoleculeData.GeneralCutOutputFactors RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputKernelComposition

variable {target : MoleculeData} {dimension : ℕ}

-- copy of the private isolated_output_readback in Section92ActualCanonicalCThreeNativeEvent
private theorem isolated_output_readback
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) (dimension : ℕ)
    (pair : Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection false).incidence) :
    generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection
        (recoverOriginalCutPair M path selection dimension pair)) = pair := by
  let whole := MixedFixedRootComposition.wholeOf M path selection pair
  let original := MixedFixedRootComposition.unaffectedInverseState M path selection
    unaffected dimension whole
  have inverse := MixedFixedRootComposition.originalState_unaffectedInverseState M path
    selection unaffected dimension whole
  have outputs : generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection original) =
        pair := by
    rw [inverse]
    exact Prod.ext (MixedFixedRootComposition.outputState_wholeOf_true M path selection pair)
      (MixedFixedRootComposition.outputState_wholeOf_false M path selection pair)
  have recover := recoverOriginalCutPair_read M path selection dimension original
  rw [outputs] at recover
  rw [recover]
  exact outputs

private theorem neg_mul_add_le {gamma a b : ℝ} (gammaNonnegative : 0 ≤ gamma) (hb : 0 ≤ b) :
    -gamma * (a + b) ≤ -gamma * a := by
  nlinarith [mul_nonneg gammaNonnegative hb]

/-- **An isolated node with an event.** The fixed reading of every parent on
the support of the current (the state of the isolated piece `B`) lies in the
event `E f` of the parent's free reading `f`. The isolated kernel is the
constant source of `B` at the copied boundary of `f`; with the piece's
epsilon factor its mass on `E f` is at most `m` (the hypothesis `mass`, for
every free state and every boundary). The step drops the piece's own bottom
Gaussian (`exp(-γ E_B) ≤ 1`, the event carries its own box) and the speed
factors of the piece's atoms (each at least one); the free bottom Gaussian
and the unpaid speed of the continuation pass through. Cost: `m`. -/
theorem isolated_event_inventory_at_costB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      R.wf.linePathWellFormed selection))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection (.isolated selection unaffected) next.1
        next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (E : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence →
      Set (Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData R.data R.wf selection false).incidence))
    (measurableE : ∀ free, MeasurableSet (E free))
    (event : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ThirtyThreeB.leafReader R.data R.wf selection dimension parent ∈
        E (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent))
    (m : ℝ)
    (mass : ∀ free boundary, ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      isolatedKernel (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false) dimension epsilon boundary
          (E free) ≤ ENNReal.ofReal m)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R selection (.isolated selection unaffected) next
      epsilon) gamma G (ENNReal.ofReal m * C) := by
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top previous.1, ?_⟩
  intro scalar free
  let B := generalCutOutputData R.data R.wf selection false
  let U := fun parent => current.lift (fun _ original => G original) scalar parent
  let recover := fun child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence =>
    recoverOriginalCutPair R.data R.wf selection dimension (free, child)
  let tail := ENNReal.ofReal (nativeUnpaidSpeedB next.2 dimension free)
  let freeGaussian := ENNReal.ofReal (Real.exp (-gamma *
    ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))
  let D := (C * freeGaussian) / tail
  let kernel := isolatedKernel B (generalCutOutputData_wellFormed R.data R.wf selection false)
    dimension epsilon (copiedBoundary R.data R.wf selection R.full dimension free)
  have measurableU : Measurable U :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have fixedRead (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      ThirtyThreeB.leafReader R.data R.wf selection dimension (recover child) = child :=
    congrArg Prod.snd (isolated_output_readback R.data R.wf selection unaffected dimension
      (free, child))
  have freeRead (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension (recover child) =
        free :=
    ActualNativeKeptFreeReadback.freeReader_recover_of_full R.data R.wf selection dimension
      R.full (free, child)
  have pointwise (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      U (recover child) ≤ (E free).indicator (fun _ => D) child := by
    by_cases nonzero : U (recover child) = 0
    · rw [nonzero]
      exact bot_le
    · have member : child ∈ E free := by
        have inside := event scalar (recover child) nonzero
        rwa [fixedRead child, freeRead child] at inside
      rw [Set.indicator_of_mem member]
      have contact := supported scalar (recover child) nonzero
      have unpaid := unpaid_speed_after_unselected_le selection next.2 dimension epsilon
        (recover child) contact
      rw [freeRead child] at unpaid
      have unpaidEq : nativeUnpaidSpeedB (CoSpineB.kept selection (.isolated selection unaffected)
          next.1 next.2) dimension (recover child) =
          ∏ atom ∈ Finset.univ \ (selectedAtomsB next.2).map
            (ActualProfileCutTree.P818.outputAtomEmbedding R.data R.wf selection true),
            atomSpeed R.wf dimension (recover child) atom := rfl
      have energy := Section92ActualOriginalPrefixBottomEnergy.actual_isolated_bottom_energy_add
        R.data R.wf selection unaffected dimension (recover child)
      rw [freeRead child] at energy
      have gaussian : ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖((recover child).1 edge).2‖ ^ 2)) ≤
          freeGaussian := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [energy]
        exact neg_mul_add_le gammaNonnegative (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        U (recover child) ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖((recover child).1 edge).2‖ ^ 2))) /
            ENNReal.ofReal (nativeUnpaidSpeedB
              (CoSpineB.kept selection (.isolated selection unaffected) next.1 next.2)
                dimension (recover child)) := previous.2 scalar (recover child)
        _ ≤ (C * freeGaussian) / tail := by
          apply ENNReal.div_le_div (mul_le_mul' le_rfl gaussian)
          rw [unpaidEq]
          exact ENNReal.ofReal_le_ofReal unpaid
  have pullback : (current.afterKept R selection (.isolated selection unaffected) next
      epsilon).lift (fun _ original => G original) scalar free =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
        ∫⁻ child, U (recover child) ∂kernel := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
      (∫⁻ parent, U parent ∂(.isolated selection unaffected : KeptStep R.data R.wf selection).kernel
        R.full dimension epsilon free) = _
    rw [KeptStep.kernel, lintegral_recoveredStepKernel R.data R.wf selection R.full dimension
      (isolatedKernel B (generalCutOutputData_wellFormed R.data R.wf selection false)
        dimension epsilon) free measurableU]
  rw [pullback]
  calc
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
        ∫⁻ child, U (recover child) ∂kernel ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
          ∫⁻ child, (E free).indicator (fun _ => D) child ∂kernel :=
      mul_le_mul' le_rfl (lintegral_mono pointwise)
    _ = D * (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
          kernel (E free)) := by
      rw [lintegral_indicator_const (measurableE free)]
      ac_rfl
    _ ≤ D * ENNReal.ofReal m := mul_le_mul' le_rfl (mass free _)
    _ = (ENNReal.ofReal m * C * freeGaussian) / tail := by
      simp only [D, div_eq_mul_inv]
      ac_rfl

/-- **One actual isolated node with an event**, read from the actual chosen
operation: the certificate is the node equation of a kept isolated step. -/
theorem isolated_event_node_inventoryB (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (selection : Finset R.data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      R.wf.linePathWellFormed selection))
    (nodeEq : node = PeelNodeB.ofKept selection (.isolated selection unaffected))
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (E : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence →
      Set (Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData R.data R.wf selection false).incidence))
    (measurableE : ∀ free, MeasurableSet (E free))
    (event : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ThirtyThreeB.leafReader R.data R.wf selection dimension parent ∈
        E (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent))
    (m : ℝ)
    (mass : ∀ free boundary, ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      isolatedKernel (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false) dimension epsilon boundary
          (E free) ≤ ENNReal.ofReal m)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C)
    (readback : AfterActualNodeReadbackB R node next epsilon current after) :
    GaussianInventoryAtB after gamma G (ENNReal.ofReal m * C) := by
  subst nodeEq
  have bound := isolated_event_inventory_at_costB R selection unaffected next current epsilon
    gamma gammaNonnegative G measurableG measurableCurrent supported E measurableE event m mass
      C previous
  have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
  exact gaussian_inventory_at_transportB sameR.symm sameNext afterRead.symm gamma G _ bound

end IsolatedEvent

/-! ## A kept `{3}` node at a site -/

section KeptThreeNode

open ActualNormalThreeAngularChart

variable {target : MoleculeData} {dimension : ℕ}

/-- **The node is a kept `{3}` node at `site`**: a kept normal C step at
`site`, or a kept normal O step whose deleted site is `site`. The selection
is `univ.erase site` in both cases. -/
def KeptThreeNodeAt {data : MoleculeData} {wf : data.WellFormed} (node : PeelNodeB data wf)
    (site : data.incidence.Atom) : Prop :=
  (∃ (kind : data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry data site),
      node = PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry)) ∨
    (∃ (child : MoleculeData) (deletion : ODeletion data child)
        (shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.PieceIsThree Finset.univ Finset.univ),
      deletion.site.atom = site ∧
        node = PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom)
          (.normalThree deletion shape))

/-- A kept normal C node at `site` is a kept `{3}` node at `site`. -/
theorem KeptThreeNodeAt.of_normalC {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} {site : data.incidence.Atom}
    {kind : data.incidence.atomKind site = .C}
    {shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ}
    {geometry : ActualMixedNormalAngularPrefix.CGeometry data site}
    (nodeEq : node = PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry)) :
    KeptThreeNodeAt node site :=
  Or.inl ⟨kind, shape, geometry, nodeEq⟩

/-- A kept normal O node is a kept `{3}` node at its deleted site. -/
theorem KeptThreeNodeAt.of_normalThree {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} {child : MoleculeData} {deletion : ODeletion data child}
    {shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ}
    (nodeEq : node = PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom)
      (.normalThree deletion shape)) :
    KeptThreeNodeAt node deletion.site.atom :=
  Or.inr ⟨child, deletion, shape, rfl, nodeEq⟩

/-- The selection of a kept `{3}` node at `site` is `univ.erase site`. -/
theorem KeptThreeNodeAt.selection_eq {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} {site : data.incidence.Atom} (kept : KeptThreeNodeAt node site) :
    node.selection = Finset.univ.erase site := by
  rcases kept with ⟨kind, shape, geometry, nodeEq⟩ | ⟨child, deletion, shape, sameSite, nodeEq⟩
  · rw [nodeEq]
    rfl
  · rw [nodeEq, ← sameSite]
    rfl

/-- **One actual kept `{3}` node with a window read at the free state.** The
node is read from the actual chosen operation (`AfterActualNodeReadbackB`);
the certificate `KeptThreeNodeAt node site` says which kept `{3}` step it is.
The cost `width · collisionLocalizationMass γ d` does not depend on the
window's position. -/
theorem kept_three_window_node_inventoryB (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (site : R.data.incidence.Atom) (kept : KeptThreeNodeAt node site)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (lower : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence → ℝ) (width : ℝ)
    (window : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 site ∈ Set.Ioo
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
          dimension parent))
        (lower (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
          dimension parent) + width))
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C)
    (readback : AfterActualNodeReadbackB R node next epsilon current after) :
    GaussianInventoryAtB after gamma G
      (ENNReal.ofReal width * collisionLocalizationMass gamma dimension * C) := by
  rcases kept with ⟨kind, shape, geometry, nodeEq⟩ | ⟨child, deletion, shape, sameSite, nodeEq⟩
  · subst nodeEq
    have bound := kept_c_window_inventory_at_costB R site kind shape geometry next current
      positiveDimension epsilon gamma positive gammaPositive G measurableG measurableCurrent
        supported lower width window C previous
    have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
    exact gaussian_inventory_at_transportB sameR.symm sameNext afterRead.symm gamma G _ bound
  · subst sameSite
    subst nodeEq
    have bound := kept_three_window_inventory_at_costB R deletion shape next current
      positiveDimension epsilon gamma positive gammaPositive G measurableG measurableCurrent
        supported lower width window C previous
    have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
    exact gaussian_inventory_at_transportB sameR.symm sameNext afterRead.symm gamma G _ bound

end KeptThreeNode

/-! ## Transfers of the actual extended prefix -/

section PrefixNode

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The actual node of the extended prefix at a nonterminal index: the node
exposed by `actual_build_prefix_headB` (the same choice as the fold's). -/
abbrev actualPrefixNodeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    PeelNodeB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf :=
  Classical.choose (actual_build_prefix_headB output leaf select noTwo n more)

end PrefixNode

section Prefix

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The prefix lift of the Gaussian test at a guarded index: the integrand of
the fold whose support the event transfers read. -/
abbrev actualPrefixGaussianLiftB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence → ℝ≥0∞ :=
  (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices orientations
    schedule theta beta q ell before highest n bound).1.lift
      (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original)

/-- **A node transfer from a step at the actual node.** The setup of
`actual_prefix_default_transferB`: the previous inventory, the head (the SAME
prefix current reindexed to the node's spine), its measurability and regular
support, the node readback; a node-level inventory step with cost `c` at the
actual node is then a node transfer with cost `c`. -/
theorem actual_prefix_transfer_of_node_stepB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (c : ℝ≥0∞)
    (nodeStep : ∀ (next : CoSpineBOn
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          (actualPrefixNodeB output leaf select noTwo index more).selection).data
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          (actualPrefixNodeB output leaf select noTwo index more).selection).wf)
      (head : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
        ⟨.cut (actualPrefixNodeB output leaf select noTwo index more).selection next.1
          (.leaf _ _), (actualPrefixNodeB output leaf select noTwo index more).node next.1
            next.2⟩)
      {afterR : FreeRemainder (output.word.target leaf.1)}
      {afterSpine : CoSpineBOn afterR.data afterR.wf} (after : CPSAtB d afterR afterSpine),
      afterR = (actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (actualPrefixNodeB output leaf select noTwo index more).selection →
      HEq next afterSpine →
      Measurable (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq alpha Cv) →
      head.JointMeasurable →
      (∀ scalar parent, head.lift (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd
          two f0 finite output leaf select noTwo choices orientations schedule theta beta Bq alpha
            Cv original) scalar parent ≠ 0 →
        ∀ atom, parent ∈ (canonicalFamily
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            atom).definition73RegularContactStateSet p.epsilon) →
      head.lift = (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift →
      ∀ C : ℝ≥0∞, GaussianInventoryAtB head gamma
          (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta beta Bq alpha Cv) C →
        AfterActualNodeReadbackB (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
          (actualPrefixNodeB output leaf select noTwo index more) next p.epsilon head after →
        GaussianInventoryAtB after gamma
          (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta beta Bq alpha Cv) (c * C)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more c := by
  intro C previousInventory
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
  change GaussianInventoryAtB (actualRun index (Or.inl (Nat.lt_of_succ_lt more))).1 gamma G C
    at previousInventory
  change GaussianInventoryAtB (actualRun (index + 1) (Or.inl more)).1 gamma G (_ * C)
  let previous := actualRun index (Or.inl (by omega))
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  let exposed := actual_build_prefix_headB output leaf select noTwo index more
  let node := Classical.choose exposed
  let remainder := Classical.choose_spec exposed
  let sameR := Classical.choose remainder
  let facts := Classical.choose_spec remainder
  let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
    Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
      CoSpineBOn R.data R.wf) sameR)
        (actualBuildPrefixSpineB output leaf select noTwo (index + 1))
  let head := previous.1.reindexSpine facts.2.1
  have nodeRead := actual_prefix_step_readbackB p output leaf select noTwo choices theta Q
    originalSupport index more
  change ActualPrefixNodeCasesB R.data R.wf node ∧
    HEq next (actualBuildPrefixSpineB output leaf select noTwo (index + 1)) ∧
    HEq head previous.1 ∧ _ ∧
    AfterActualNodeReadbackB R node next p.epsilon head
      (actualRun (index + 1) (Or.inl more)).1 at nodeRead
  have liftEq : head.lift = previous.1.lift := by
    funext F scalar state
    exact CPSAtB.reindexSpine_lift facts.2.1 previous.1 F scalar state
  have measurableG : Measurable G :=
    (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound alpha Cv index previous.1.lift
          previous.2.joint).1
  have measurableHead : head.JointMeasurable := by
    intro F measurableF
    change Measurable (fun state : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
      head.lift F state.1 state.2)
    rw [liftEq]
    exact previous.2.joint_measurable F measurableF
  have regular : ∀ scalar state,
      head.lift (fun _ original => G original) scalar state ≠ 0 →
      ∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
        p.epsilon := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact (covered_speed_gaussian_actual_prefix_source_supportB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ _ => 1) scalar state
            (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
              coveredWeightedActualPrefixB] using nonzero)).1
  have headInventory : GaussianInventoryAtB head gamma G C :=
    gaussian_inventory_at_reindexB facts.2.1 previous.1 gamma G C previousInventory
  exact nodeStep next head (actualRun (index + 1) (Or.inl more)).1 sameR nodeRead.2.1
    measurableG measurableHead regular liftEq C headInventory nodeRead.2.2.2.2

/-- **Item 1: a kept `{3}` node with a window read at the free state.** At an
index whose actual node is a kept `{3}` node at `site`
(`KeptThreeNodeAt`, the caller's case analysis of the node readback), with a
window `Ioo (lower f) (lower f + width)` whose position `lower f` may depend
on the free reading `f` of the parent, and the support statement "the prefix
lift is nonzero at the parent ⇒ the site clock lies in the window of the
parent's free reading", the node transfers with cost
`width · collisionLocalizationMass γ d`. -/
theorem actual_prefix_kept_three_window_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (lower : Definition73AllEdgeRealAssociatedVariables d
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (Finset.univ.erase site)).data.incidence → ℝ) (width : ℝ)
    (window : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo
          (lower (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            (Finset.univ.erase site) d parent))
          (lower (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            (Finset.univ.erase site) d parent) + width)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal width * collisionLocalizationMass gamma d) := by
  apply actual_prefix_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv index more
  intro next head afterR afterSpine after sameR sameNext measurableG measurableHead regular
    liftEq C headInventory readback
  refine kept_three_window_node_inventoryB _ _ next head after sameR sameNext site kept
    (by omega) p.epsilon gamma p.epsilon_positive gammaPositive _ measurableG measurableHead
      regular lower width ?_ C headInventory readback
  rw [liftEq]
  exact window

/-- **Item 2: the `TimesNear` window.** When the leaf's goodness restriction
has `TimesNear site earlier` for an atom `earlier` still in the free
remainder after the node (Definition 9.4(3a), the earlier component is cut
later in the fold), the window is `(t_earlier − 2ε^υ, t_earlier + 2ε^υ)`,
read at the free state, of width `4ε^υ`; its support is
`covered_speed_gaussian_actual_prefix_timesNearB`. -/
theorem actual_prefix_kept_three_timesNear_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (earlier : ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
      (Finset.univ.erase site)).data.incidence.Atom)
    (timesNear : (goodnessContext input output.word leaf).TimesNear
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).atom site)
      (((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (Finset.univ.erase site)).atom earlier)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (4 * RawIncidence.farThreshold d p.epsilon) *
        collisionLocalizationMass gamma d) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  let parentEarlier := ActualProfileCutTree.P818.outputAtomEmbedding R.data R.wf
    (Finset.univ.erase site) true earlier
  refine actual_prefix_kept_three_window_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv index more site kept
        (fun free => free.2 earlier - 2 * RawIncidence.farThreshold d p.epsilon)
        (4 * RawIncidence.farThreshold d p.epsilon) ?_
  intro scalar parent nonzero
  have near := covered_speed_gaussian_actual_prefix_timesNearB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index
        (Or.inl (Nat.lt_of_succ_lt more)) site parentEarlier timesNear (fun _ _ => 1) scalar parent
          (by simpa only [mul_one] using nonzero)
  have positiveThreshold : 0 < RawIncidence.farThreshold d p.epsilon :=
    initialLinkFarFactor_pos p.epsilon_positive
  rw [abs_le] at near
  show parent.2 site ∈ Set.Ioo (parent.2 parentEarlier - 2 * RawIncidence.farThreshold d p.epsilon)
    (parent.2 parentEarlier - 2 * RawIncidence.farThreshold d p.epsilon +
      4 * RawIncidence.farThreshold d p.epsilon)
  constructor <;> linarith [near.1, near.2]

/-- **Item 3: a window fixed in advance.** For a window `Ioo a b` fixed
before the node (for instance the near half `(c − ε^υ, c + ε^υ)` of a `{33A}`
node), with its support statement left as the premise `window`, the node
transfers with cost `(b − a) · collisionLocalizationMass γ d`. -/
theorem actual_prefix_kept_three_constant_window_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (a b : ℝ)
    (window : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (b - a) * collisionLocalizationMass gamma d) := by
  refine actual_prefix_kept_three_window_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv index more site kept
        (fun _ => a) (b - a) ?_
  intro scalar parent nonzero
  have upper : a + (b - a) = b := by ring
  simp only [upper]
  exact window scalar parent nonzero

/-- The near window `(c − ε^υ, c + ε^υ)` fixed in advance: cost
`2ε^υ · collisionLocalizationMass γ d`. -/
theorem actual_prefix_kept_three_near_window_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (center : ℝ)
    (window : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo (center - RawIncidence.farThreshold d p.epsilon)
          (center + RawIncidence.farThreshold d p.epsilon)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (2 * RawIncidence.farThreshold d p.epsilon) *
        collisionLocalizationMass gamma d) := by
  have transfer := actual_prefix_kept_three_constant_window_transferB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive gamma
      gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
        more site kept _ _ window
  have width : center + RawIncidence.farThreshold d p.epsilon -
      (center - RawIncidence.farThreshold d p.epsilon) =
      2 * RawIncidence.farThreshold d p.epsilon := by ring
  rwa [width] at transfer

/-- **Item 4: an isolated node with an event.** At an index whose actual
node is the kept isolated step of `selection` (the node equation `nodeEq`),
for events `E f` on the piece's all-edge variables (measurable, possibly
depending on the free reading `f` of the parent), the support statement
"the prefix lift is nonzero at the parent ⇒ the piece reading of the parent
lies in `E` of its free reading" and the pointwise normalized mass bound
`ofReal(ε-factor of B) · κ(E f) ≤ ofReal m` of the fold's isolated kernel `κ`
(the constant source of the piece) at every boundary, the node transfers with
cost `m`. The event mass is stated against the unweighted kernel: the step
pays the piece's bottom Gaussian by `exp(-γ E_B) ≤ 1` and the piece's speed
factors by their lower bound one (`isolated_event_inventory_at_costB`), so
the event must carry the piece's box (velocity cap, position box, time
domain) itself. -/
theorem actual_prefix_isolated_event_transferB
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
    (E : Definition73AllEdgeRealAssociatedVariables d
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          selection).data.incidence →
      Set (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
            false).incidence))
    (measurableE : ∀ free, MeasurableSet (E free))
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          E (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent))
    (m : ℝ)
    (mass : ∀ free boundary, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
            false).incidence p.epsilon) *
      isolatedKernel (generalCutOutputData
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
        (generalCutOutputData_wellFormed
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
        d p.epsilon boundary (E free) ≤ ENNReal.ofReal m) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more (ENNReal.ofReal m) := by
  apply actual_prefix_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv index more
  intro next head afterR afterSpine after sameR sameNext measurableG measurableHead regular
    liftEq C headInventory readback
  refine isolated_event_node_inventoryB _ _ next head after sameR sameNext selection unaffected
    nodeEq p.epsilon gamma gammaNonnegative _ measurableG measurableHead regular E measurableE ?_
      m mass C headInventory readback
  rw [liftEq]
  exact event

end Prefix

end

end Boltzmann.Estimates.Section92ActualEventTransfersB
