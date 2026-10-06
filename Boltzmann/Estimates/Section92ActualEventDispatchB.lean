module

public import Boltzmann.Estimates.Section92ActualPrefixBlockReaderB
public import Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB
public import Boltzmann.Estimates.Section92ActualEventSectorB
public import Boltzmann.Estimates.Section92ActualPerLeafRateB
public import Boltzmann.Estimates.Section92ActualThirtyThreeBNodeMassB
public import Boltzmann.Estimates.Section92ActualGoodThreeTransfersB

/-!
# The per-leaf event cost of the extended fold, dispatched by the plan block

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78) (printed pp. 88–89), Propositions 9.1–9.3 (pp. 75–83), Definition 9.4
and Remark 9.5 (p. 76, pp. 83–84).

The node at index `n` of the actual extended prefix peels the `n`-th block
`B` of the reversed refined plan (`Section92ActualPrefixBlockReaderB`). This
module defines ONE event cost function `eventCostB … n` of the leaf, read from
`B` and from the Definition 9.4 classification of `B`'s component, and proves
its node transfers `PrefixNodeTransferB … n more (eventCostB … n)` at every
lattice label, choice, orientation, schedule and angle
(`eventCostB_transferB`), together with the per-node bounds of the per-leaf
rate (`Section92ActualPerLeafRateB`).

## The cost of the node of a block

* `{2}` block and selected `{3}` block: the literal cost of the node (`1`).
* Unselected `{3}` block of a `{3}` component:
  - good with the `TimesNear` window of (9.46): `4 ε^υ · L(γ)`
    (`actual_prefix_kept_three_timesNear_transferB`, the site and the earlier
    atom derived from the block);
  - good and carrying an initial-gain mark (and no `TimesNear` window): the
    literal `τ · L(γ)`, its `ε^υ` being paid by the gain weight of the block;
  - good through a near end pair (velocity or position): the derived
    `goodThree_pair_transferB`, the good `{3}` rate
    `C ε^υ |log ε|^(d Cv + 1) (1 + τ)`;
  - good otherwise (external position, initial links): the named transfer
    `GoodThreeTransfersB` with the same rate;
  - not good: the literal `τ · L(γ)`.
* Unselected `{3}` block of a `{33A}` pair (its first block): the named
  transfer `ThirtyThreeATransfersB` when good, cost
  `ε^υ |log ε|^((d+1) max 0 Cv + 3) + 2 ε^υ · L(γ)` (it is produced by
  `thirtyThreeA_event_transferB` of `Section92ActualGoodThreeTransfersB` from
  the chart data of the node and the support of the `{33A}` node event), else
  the literal `τ · L(γ)`.
* Isolated block of a `{4}`: good without a gain mark, the named transfer
  `GoodFourTransfersB` (cost of `actual_prefix_isolated_good_four_transferB`);
  otherwise the bad `{4}` transfer `actual_prefix_isolated_bad_four_transferB`
  with `one` derived from the block, cost `ε^(-(d-1)) |log ε|^K`.
* Isolated block of a `{44}`: the named transfer `FortyFourTransfersB` (cost of
  `actual_prefix_isolated_good_fortyFour_transferB`).
* `{33B}` block: the literal cost `M · exp (2 γ cap²)` with the node mass.

Here `L(γ) = collisionLocalizationMass γ d`; with the fold parameter
`γ = γ₀ |log ε|^(-2 Cv)` it is `cL · |log ε|^(Cv d)`
(`collisionLocalizationMass_fold_eq`).

## The per-node bounds

`eventCostB_unitB` (unit nodes cost at most `1`) and `eventCostB_lossB` (a
loss node, weighted by the gain weight of its block, costs at most
`c₁ |log ε|^K₁` times the (9.78) factor of its block) are the node hypotheses
`unitNodes`, `lossNodes` of `sector_constant_le_nineEightyOneB`;
`eventCostB_fold_dispatchB` collects them at the fold parameter.

## Nonclaims

The four named transfers (`ThirtyThreeATransfersB`, `GoodThreeTransfersB`,
`GoodFourTransfersB`, `FortyFourTransfersB`) are hypotheses in the exact
transfer shape `PrefixNodeTransferB … n more cost`; they are produced
elsewhere: the `{33A}` node (its chart data and node-event support, see
`thirtyThreeA_event_transferB`), the external-position and initial-link
branches of (9.46), the good `{4}` branches of (9.50) (the slot
identification of the `{4}` piece and the link branches), and the `{44}`
shape certificate, whose regularity after fixing is not a clause of
Definition 9.4(3d). No terminal cost and no rate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEventDispatchB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualCanonicalNodeStepsB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventSectorB Section92ActualEventTransfersB
open Section92ActualIsolatedEventTransfersB Section92ActualIsolatedGoodEventMass
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualPrefixBlockReaderB Section92ActualThirtyThreeBNodeMassB
open Section92ThirtyThreeBLeafKernelMass
open Section92ActualGoodThreeTransfersB Section92ActualGoodThreeEventVolume
open scoped ENNReal

noncomputable section

/-! ## The literal node cost of a known node -/

section LiteralCost

variable {target : MoleculeData} {dimension : ℕ}

private theorem keptGaussianCostB_congr (R : FreeRemainder target)
    {selection selection' : Finset R.data.incidence.Atom} (same : selection = selection')
    (step : KeptStep R.data R.wf selection) (step' : KeptStep R.data R.wf selection')
    (sameStep : HEq step step') (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCostB R selection' step' epsilon gamma a b center radius =
      keptGaussianCostB R selection step epsilon gamma a b center radius := by
  subst same
  cases eq_of_heq sameStep
  rfl

/-- The fold cost of a kept node is its kept cost. -/
theorem nodeGaussianCostB_ofKept (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ)
    (M cap : ℝ) :
    nodeGaussianCostB R (PeelNodeB.ofKept selection step) epsilon gamma a b center radius M cap =
      keptGaussianCostB R selection step epsilon gamma a b center radius := by
  have kept : ∃ (selection' : Finset R.data.incidence.Atom)
      (step' : KeptStep R.data R.wf selection'),
      PeelNodeB.ofKept selection step = PeelNodeB.ofKept selection' step' :=
    ⟨selection, step, rfl⟩
  unfold nodeGaussianCostB
  rw [dite_eq_left kept]
  obtain ⟨same, sameStep⟩ := peelNodeB_ofKept_injective
    (Classical.choose_spec (Classical.choose_spec kept))
  exact keptGaussianCostB_congr R same step _ sameStep epsilon gamma a b center radius

/-- The fold cost of a node that is neither kept nor `{33B}` is `1`. -/
theorem nodeGaussianCostB_of_selected (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf)
    (notKept : ∀ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), node ≠ PeelNodeB.ofKept selection step)
    (notThirtyThree : ∀ (selection : Finset R.data.incidence.Atom)
      (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      node ≠ ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩)
    (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ)
    (M cap : ℝ) :
    nodeGaussianCostB R node epsilon gamma a b center radius M cap = 1 := by
  unfold nodeGaussianCostB
  rw [dite_eq_right (fun ⟨selection, step, same⟩ => notKept selection step same),
    ite_eq_right (fun ⟨selection, leaf, same⟩ => notThirtyThree selection leaf same)]

/-- The fold cost of a `{33B}` node is `M · exp (2 γ cap²)`. -/
theorem nodeGaussianCostB_thirtyThreeB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ)
    (M cap : ℝ) :
    nodeGaussianCostB R ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩
        epsilon gamma a b center radius M cap =
      ENNReal.ofReal M * ENNReal.ofReal (Real.exp (gamma * (2 * cap ^ 2))) := by
  unfold nodeGaussianCostB
  rw [dite_eq_right (fun ⟨selection', step, same⟩ =>
      ofKept_ne_thirtyThreeBB selection' step selection leaf same.symm),
    ite_eq_left ⟨selection, leaf, rfl⟩]

/-- The kept cost of a kept `{2}` leaf is `1`. -/
theorem keptGaussianCostB_of_two (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (two : keptTagB step = .two) (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCostB R selection step epsilon gamma a b center radius = 1 := by
  cases step with
  | normalThree deletion shape => cases two
  | sameSideTwo deletion shape sameSide => rfl
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed => rfl
  | normalC site kind shape geometry => cases two
  | twoC site kind shape side sideShape => rfl
  | isolated selected unaffected => cases two

/-- The fold cost of a kept `{3}` node at `site` is its clock window times
`L(γ)`. -/
theorem nodeGaussianCostB_of_keptThree (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf) (site : R.data.incidence.Atom)
    (kept : KeptThreeNodeAt node site)
    (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension) (radius : R.data.incidence.Edge → ℝ)
    (M cap : ℝ) :
    nodeGaussianCostB R node epsilon gamma a b center radius M cap =
      volume (Set.Ioo (a site) (b site)) * collisionLocalizationMass gamma dimension := by
  rcases kept with ⟨kind, shape, geometry, rfl⟩ | ⟨child, deletion, shape, rfl, rfl⟩
  · rw [nodeGaussianCostB_ofKept]
    rfl
  · rw [nodeGaussianCostB_ofKept]
    rfl

end LiteralCost

/-! ## The literal step cost of the actual prefix -/

section LiteralStep

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The literal step cost at a nonterminal index is the fold cost of the
actual node, with the layer window `(a, b)` of width `τ`. -/
theorem actualPrefixGaussianStepCostB_eq_node (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (gamma : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    ∃ (a b : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom → ℝ)
      (center : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge →
        Position d)
      (radius : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge →
        ℝ),
      (∀ atom, b atom - a atom = (input.tau.1 : ℝ)) ∧
      actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n =
        nodeGaussianCostB (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
          (actualPrefixNodeB output leaf select noTwo n more) p.epsilon gamma a b center radius M
          (|Real.log p.epsilon| ^ Cv) := by
  refine ⟨fun atom => (((source.molecule.data.layers.atomLayer
      ((output.word.trace leaf.1).retainedAtomEmbedding
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom atom))).val : ℝ) - 1) *
          (input.tau.1 : ℝ),
    fun atom => ((source.molecule.data.layers.atomLayer
      ((output.word.trace leaf.1).retainedAtomEmbedding
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom atom))).val : ℝ) *
          (input.tau.1 : ℝ),
    fun edge => latticePosition (alpha
      (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge)))),
    fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge)),
    fun atom => by ring, ?_⟩
  unfold actualPrefixGaussianStepCostB
  rw [dite_eq_left more]

/-- The literal step cost at a `{2}` block is `1`. -/
theorem literal_cost_of_twoB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (gamma : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (two : B.tag = .two) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n = 1 := by
  obtain ⟨a, b, center, radius, -, costEq⟩ := actualPrefixGaussianStepCostB_eq_node p output leaf
    select noTwo gamma alpha Cv M n more
  obtain ⟨selection, step, tagEq, nodeEq⟩ := actual_prefix_node_twoB output leaf select noTwo n
    more B block two
  rw [costEq, nodeEq, nodeGaussianCostB_ofKept]
  exact keptGaussianCostB_of_two _ selection step tagEq _ _ _ _ _ _

/-- The literal step cost at a selected `{3}` block is `1`. -/
theorem literal_cost_of_selectedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (gamma : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (selected : B.select = true) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n = 1 := by
  obtain ⟨a, b, center, radius, -, costEq⟩ := actualPrefixGaussianStepCostB_eq_node p output leaf
    select noTwo gamma alpha Cv M n more
  obtain ⟨notKept, notThirtyThree⟩ := actual_prefix_node_selectedB output leaf select noTwo n
    more B block three selected
  rw [costEq]
  exact nodeGaussianCostB_of_selected _ _ notKept notThirtyThree _ _ _ _ _ _ _ _

/-- The literal step cost at an unselected `{3}` block is `τ · L(γ)`. -/
theorem literal_cost_of_threeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (gamma : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n =
      ENNReal.ofReal (input.tau.1 : ℝ) * collisionLocalizationMass gamma d := by
  obtain ⟨a, b, center, radius, width, costEq⟩ := actualPrefixGaussianStepCostB_eq_node p output
    leaf select noTwo gamma alpha Cv M n more
  obtain ⟨site, kept, -⟩ := actual_prefix_node_threeB output leaf select noTwo n more B block three
    unselected
  rw [costEq, nodeGaussianCostB_of_keptThree _ _ site kept, Real.volume_Ioo, width]

/-- The literal step cost at a `{33B}` block is `M · exp (2 γ cap²)`. -/
theorem literal_cost_of_thirtyThreeBB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (gamma : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (tag : B.tag = .thirtyThreeB) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n =
      ENNReal.ofReal M *
        ENNReal.ofReal (Real.exp (gamma * (2 * (|Real.log p.epsilon| ^ Cv) ^ 2))) := by
  obtain ⟨a, b, center, radius, -, costEq⟩ := actualPrefixGaussianStepCostB_eq_node p output leaf
    select noTwo gamma alpha Cv M n more
  obtain ⟨leaf33, nodeEq⟩ := actual_prefix_node_thirtyThreeBB output leaf select noTwo n more B
    block tag
  rw [costEq, nodeEq, nodeGaussianCostB_thirtyThreeB]

end LiteralStep

/-! ## The classification of the block's component -/

section BlockClass

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The component of the block is good (Definition 9.4(3), with the corrected
initial-gain branch), among the components listed before it. -/
def BlockGoodB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source) X

/-- The component of the block carries an initial-gain mark. -/
def BlockGainMarkedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms

/-- The component of the block is a `{33A}` pair. -/
def BlockThirtyThreeAB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧ X.IsThirtyThreeA

/-- The component of the block is a `{4}`. -/
def BlockFourB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧ X.IsFour

/-- The `TimesNear` branch of Definition 9.4(3a) holds for the block's
component `{a}`: an atom `n'` of an earlier component, with a free end or a
bond at it, has `|t_a − t_n'| ≤ ε^υ` throughout the restriction. -/
def BlockTimesNearB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧ ∃ (n' : (output.word.target leaf.1).incidence.Atom)
      (e' : (output.word.target leaf.1).incidence.Port),
      RawIncidence.GoodnessContext.EarlierLivePort
          ((outputMolecule output.word leaf).take B.source) n' e' ∧
        (goodnessContext input output.word leaf).TimesNear a n'

end BlockClass

/-! ## The event costs -/

section Costs

/-- The `TimesNear` window cost `4 ε^υ · L(γ)`. -/
def timesNearCostB (d : ℕ) (epsilon gamma : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * RawIncidence.farThreshold d epsilon) * collisionLocalizationMass gamma d

/-- The `{33A}` cost at the `{3}` node: the tube estimate plus the near window
of distinct layers, `ε^υ |log ε|^((d+1) max 0 Cv + 3) + 2 ε^υ · L(γ)`. -/
def thirtyThreeACostB (d : ℕ) (epsilon gamma Cv : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) +
    ENNReal.ofReal (2 * RawIncidence.farThreshold d epsilon) * collisionLocalizationMass gamma d

/-- The cost of a good `{3}` other than the `TimesNear` window and the gain
mark: the good `{3}` rate `C ε^υ |log ε|^(d Cv + 1) (1 + τ)` (the end-pair and
external-position events) plus `ε^υ · τ · L(γ)` (the far part of the initial
link factor (3.9), `linkFactor_le_positionEvent_add_far`, times the normal
window step). -/
def goodThreeOtherCostB (d : ℕ) (Cv epsilon tau gamma : ℝ) : ℝ≥0∞ :=
  goodThreeRateB d Cv epsilon tau +
    ENNReal.ofReal (RawIncidence.farThreshold d epsilon) *
      (ENNReal.ofReal tau * collisionLocalizationMass gamma d)

/-- The bad `{4}` cost `ε^(-(d-1)) |log ε|^K` (the box event). -/
def badFourCostB (d : ℕ) (epsilon Cx Cv : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1)) * |Real.log epsilon| ^ fourLogExponent d Cx Cv)

/-- The good `{4}` cost `ε^υ ε^(-(d-1)) |log ε|^K` (the (9.16) event). -/
def goodFourCostB (d : ℕ) (epsilon Cx Cv : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
    |Real.log epsilon| ^ goodFourLogExponent d Cx Cv)

/-- The good `{44}` cost `ε^υ |log ε|^K` (the (9.49) event). -/
def fortyFourCostB (d : ℕ) (epsilon Cx Cv : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
    |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv)

end Costs

/-! ## The event cost function of a leaf -/

section EventCost

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The event cost of the node peeling the block `B` at index `n`**, read
from the block kind and the Definition 9.4 classification of its component.
`M` is the `{33B}` node mass, `Cv` the speed cap exponent, `Cx` the position
box exponent. -/
def blockEventCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) (n : ℕ) (B : BlockB (output.word.target leaf.1).incidence) :
    ℝ≥0∞ :=
  if B.tag = .three ∧ B.select = false then
    if BlockThirtyThreeAB output leaf B then
      (if BlockGoodB output leaf B then thirtyThreeACostB d p.epsilon gamma Cv
        else actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M n)
    else if BlockGoodB output leaf B then
      (if BlockTimesNearB output leaf B then timesNearCostB d p.epsilon gamma
        else if BlockGainMarkedB output leaf B then
          actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M n
        else goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma)
    else actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M n
  else if B.tag = .isolated then
    if BlockFourB output leaf B then
      (if BlockGoodB output leaf B ∧ ¬ BlockGainMarkedB output leaf B then
        goodFourCostB d p.epsilon Cx Cv
        else badFourCostB d p.epsilon Cx Cv)
    else fortyFourCostB d p.epsilon Cx Cv
  else actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M n

/-- **The event cost function of a leaf**: the event cost of the node peeling
the `n`-th block of the reversed plan (`1` past its end). It does not read
the lattice label, the choices, the orientations, the schedule or the
angles. -/
def eventCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?).elim 1
    (blockEventCostB p output leaf select noTwo gamma Cv M Cx n)

theorem eventCostB_of_block (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) (n : ℕ) (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B) :
    eventCostB p output leaf select noTwo gamma Cv M Cx n =
      blockEventCostB p output leaf select noTwo gamma Cv M Cx n B := by
  unfold eventCostB
  rw [block]
  rfl

/-- The event cost is finite. -/
theorem eventCostB_ne_top (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (Cv M Cx : ℝ) (n : ℕ) :
    eventCostB p output leaf select noTwo gamma Cv M Cx n ≠ ⊤ := by
  have literal := actualPrefixGaussianStepCostB_ne_top p output leaf select noTwo gamma
    gammaPositive (fun _ => 0) Cv M n
  have localization := collisionLocalizationMass_ne_top (d := d) gammaPositive
  unfold eventCostB
  cases (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? with
  | none => exact ENNReal.one_ne_top
  | some B =>
      simp only [Option.elim_some]
      unfold blockEventCostB
      split_ifs
      all_goals first
        | exact literal
        | exact ENNReal.add_ne_top.mpr ⟨goodThreeRateB_ne_top _ _ _ _, ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top localization)⟩
        | exact ENNReal.ofReal_ne_top
        | exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top localization
        | exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top localization⟩

end EventCost

/-! ## The named transfers produced elsewhere -/

section Named

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Named transfer: the `{3}` node of a good `{33A}` pair** (the `{33A}`
tube estimate plus the near window, `Section92ActualThirtyThreeANodeCost`, on
the extended fold): at every index whose block is the first (`{3}`) block of
a good `{33A}` component, at every label, choice, orientation, schedule and
angle. -/
def ThirtyThreeATransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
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
    B.tag = .three → B.select = false → BlockThirtyThreeAB output leaf B →
    BlockGoodB output leaf B →
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (thirtyThreeACostB d p.epsilon gamma Cv)

/-- **Named transfer: a good `{3}` through the external position condition or
the initial links of (9.46)** (neither the `TimesNear` window, an initial-gain
mark nor a near end pair, which are derived), with the cost
`goodThreeOtherCostB`: the good `{3}` rate `C ε^υ |log ε|^(d Cv + 1) (1 + τ)`
plus the far link part `ε^υ τ L(γ)`. -/
def GoodThreeTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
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
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma)

/-- **Named transfer: a good `{4}` without an initial-gain mark** (the (9.16)
event of `actual_prefix_isolated_good_four_transferB`, which needs the
identification of the Definition 9.4 ports with the slots of the piece, and
the link branches of (9.50)). -/
def GoodFourTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ) : Prop :=
  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    B.tag = .isolated → BlockFourB output leaf B → BlockGoodB output leaf B →
    ¬ BlockGainMarkedB output leaf B →
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv)

/-- **Named transfer: a `{44}`** (the (9.49) event of
`actual_prefix_isolated_good_fortyFour_transferB`, which needs the
`FortyFourShapeB` certificate and the identification of the two free ports). -/
def FortyFourTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ) : Prop :=
  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    B.tag = .isolated → ¬ BlockFourB output leaf B →
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (fortyFourCostB d p.epsilon Cx Cv)

end Named

/-! ## The transfers of the event cost -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The `TimesNear` window at the node of a good `{3}` block**, derived from
the block: the site of the kept `{3}` node is the atom of the component, and
the earlier atom of (9.46) is still free after the node. -/
theorem timesNear_block_transferB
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
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (notPair : ¬ BlockThirtyThreeAB output leaf B) (near : BlockTimesNearB output leaf B) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (timesNearCostB d p.epsilon gamma) := by
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨X, lookup, a, atomsX, n', e', live, timesNear⟩ := near
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  have blockAtoms : B.atoms = X.atoms := by
    rcases shape with ⟨-, atoms⟩ | ⟨pairA, -⟩
    · exact atoms
    · exact absurd ⟨X, lookup, pairA⟩ notPair
  have siteEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site = a :=
    Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  obtain ⟨Y, earlierY, n'In, -, -⟩ := live
  obtain ⟨earlier, earlierEq⟩ := earlier_atom_free_after_nodeB output leaf select noTwo n more B
    block site (by rw [atomsEq]; exact Finset.mem_singleton_self _) Y earlierY n' n'In
  refine actual_prefix_kept_three_timesNear_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept earlier ?_
  rw [siteEq, earlierEq]
  exact timesNear

/-- **The bad `{4}` box at the node of an isolated `{4}` block**, with the one
atom of the piece derived from the block. -/
theorem badFour_block_transferB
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
    (isolated : B.tag = .isolated) (four : BlockFourB output leaf B)
    (small : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (badFourCostB d p.epsilon Cx Cv) := by
  obtain ⟨unaffected, nodeEq, atomsRead⟩ := actual_prefix_node_isolatedB output leaf select noTwo
    n more B block isolated
  obtain ⟨X, lookup, fourX⟩ := four
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
  obtain ⟨a, atomsA, -⟩ := fourX
  have one : (prefixPieceB output leaf select noTwo n (Finset.univ.filter (fun atom =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom atom ∉
        B.atoms))).incidence.atomCount = 1 := by
    have card := congrArg Finset.card atomsRead
    have single : B.atoms.card = 1 := by
      rw [blockAtoms, atomsA, Finset.card_singleton]
    rw [Finset.card_map, Finset.card_map, Finset.card_univ, single] at card
    simpa only [Identity.card] using card
  exact actual_prefix_isolated_bad_four_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
    before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more _ unaffected nodeEq one
    small Cx radiusBound

/-- **The node transfers of the event cost.** At every lattice label, choice,
orientation, schedule and angle, and at every nonterminal index, the node of
the actual extended prefix transfers with the event cost of its block: the
literal cost (`{2}`, selected `{3}`, non-good `{3}` or `{33A}`, gain-marked
good `{3}`, `{33B}` with the node mass `M`), the derived `TimesNear` window and
bad `{4}` box, and the four named transfers. -/
theorem eventCostB_transferB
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
    (Cv M Cx : ℝ) (CvNonneg : 0 ≤ Cv) (smallQuarter : p.epsilon ≤ 1 / 4)
    (nodeMass : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv M)
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (thirtyThreeA : ThirtyThreeATransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma
      q ell before highest Cv)
    (goodThree : GoodThreeTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv)
    (goodFour : GoodFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv Cx)
    (fortyFour : FortyFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more
        (eventCostB p output leaf select noTwo gamma Cv M Cx n) := by
  intro alpha choices orientations schedule theta n more
  have below : n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  obtain ⟨B, block⟩ : ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? =
      some B := ⟨_, List.getElem?_eq_getElem below⟩
  rw [eventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block]
  have literal := actual_prefix_literal_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv M
    (nodeMass alpha choices orientations schedule theta) n more
  unfold blockEventCostB
  by_cases three : B.tag = .three ∧ B.select = false
  · rw [ite_eq_left three]
    by_cases pair : BlockThirtyThreeAB output leaf B
    · rw [ite_eq_left pair]
      by_cases good : BlockGoodB output leaf B
      · rw [ite_eq_left good]
        exact thirtyThreeA alpha choices orientations schedule theta n more B block three.1
          three.2 pair good
      · rw [ite_eq_right good]
        exact literal
    · rw [ite_eq_right pair]
      by_cases good : BlockGoodB output leaf B
      · rw [ite_eq_left good]
        by_cases near : BlockTimesNearB output leaf B
        · rw [ite_eq_left near]
          exact timesNear_block_transferB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more B block
            three.1 three.2 pair near
        · rw [ite_eq_right near]
          by_cases gain : BlockGainMarkedB output leaf B
          · rw [ite_eq_left gain]
            exact literal
          · rw [ite_eq_right gain]
            by_cases pairNear : BlockPairNearB output leaf B
            · exact PrefixNodeTransferB.mono p hd two f0 finite
                (goodThree_pair_transferB p hd two f0 finite output leaf select noTwo choices
                  orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
                  before highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg
                  smallQuarter n more B block three.1 three.2 pairNear)
                le_self_add (ENNReal.add_ne_top.mpr ⟨goodThreeRateB_ne_top _ _ _ _,
                  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
                    ENNReal.ofReal_ne_top (collisionLocalizationMass_ne_top gammaPositive))⟩)
            · exact goodThree alpha choices orientations schedule theta n more B block three.1
                three.2 pair good near gain pairNear
      · rw [ite_eq_right good]
        exact literal
  · rw [ite_eq_right three]
    by_cases isolated : B.tag = .isolated
    · rw [ite_eq_left isolated]
      by_cases four : BlockFourB output leaf B
      · rw [ite_eq_left four]
        by_cases goodFree : BlockGoodB output leaf B ∧ ¬ BlockGainMarkedB output leaf B
        · rw [ite_eq_left goodFree]
          exact goodFour alpha choices orientations schedule theta n more B block isolated four
            goodFree.1 goodFree.2
        · rw [ite_eq_right goodFree]
          exact badFour_block_transferB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta tau_same beta betaPositive gamma gammaPositive.le q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more B block
            isolated four smallFour Cx radiusBound
      · rw [ite_eq_right four]
        exact fortyFour alpha choices orientations schedule theta n more B block isolated four
    · rw [ite_eq_right isolated]
      exact literal

end Transfers

/-! ## The fold Gaussian parameter -/

section FoldGaussian

/-- The constant of `L(γ₀ |log ε|^(-2 Cv))`: `(π / γ₀)^(d/2)` times the mass
of the full collision sphere. -/
def localizationConstantB (d : ℕ) (gamma0 : ℝ) : ℝ :=
  (Real.pi / gamma0) ^ ((d : ℝ) / 2) * (HardSphere.collisionSphereMeasure d Set.univ).toReal

theorem localizationConstantB_nonneg (d : ℕ) {gamma0 : ℝ} (gamma0Positive : 0 < gamma0) :
    0 ≤ localizationConstantB d gamma0 :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le gamma0Positive.le) _) ENNReal.toReal_nonneg

/-- **`L(γ)` at the fold parameter is polylogarithmic**: at
`γ = γ₀ L^(-2 Cv)` (`L = |log ε|` in use) the Gaussian–sphere mass is
`cL · L^(Cv d)`. -/
theorem collisionLocalizationMass_fold_eq (d : ℕ) {gamma0 L Cv : ℝ} (gamma0Positive : 0 < gamma0)
    (LPositive : 0 < L) :
    collisionLocalizationMass (gamma0 * L ^ (-(2 * Cv))) d =
      ENNReal.ofReal (localizationConstantB d gamma0 * L ^ (Cv * d)) := by
  have gammaPositive : 0 < gamma0 * L ^ (-(2 * Cv)) :=
    mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)
  unfold collisionLocalizationMass
  rw [gaussianMass_eq gammaPositive]
  have powerPositive : 0 < L ^ (2 * Cv) := Real.rpow_pos_of_pos LPositive _
  have ratio : Real.pi / (gamma0 * L ^ (-(2 * Cv))) = Real.pi / gamma0 * L ^ (2 * Cv) := by
    rw [Real.rpow_neg LPositive.le]
    field_simp
  have power : (Real.pi / gamma0 * L ^ (2 * Cv)) ^ ((d : ℝ) / 2) =
      (Real.pi / gamma0) ^ ((d : ℝ) / 2) * L ^ (Cv * d) := by
    rw [Real.mul_rpow (div_nonneg Real.pi_pos.le gamma0Positive.le) powerPositive.le,
      ← Real.rpow_mul LPositive.le]
    congr 2
    ring
  rw [ratio, power]
  have sphere : HardSphere.collisionSphereMeasure d Set.univ =
      ENNReal.ofReal (HardSphere.collisionSphereMeasure d Set.univ).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [sphere, ← ENNReal.ofReal_mul (by positivity)]
  unfold localizationConstantB
  congr 1
  ring

/-- **The `{33B}` Gaussian debt at the fold parameter is a constant**:
`exp (γ · 2 cap²) = exp (2 γ₀)` at `γ = γ₀ L^(-2 Cv)`, `cap = L^Cv`. -/
theorem thirtyThreeB_debt_fold_eq {gamma0 L Cv : ℝ} (LPositive : 0 < L) :
    Real.exp (gamma0 * L ^ (-(2 * Cv)) * (2 * (L ^ Cv) ^ 2)) = Real.exp (2 * gamma0) := by
  congr 1
  have square : (L ^ Cv) ^ 2 = L ^ (2 * Cv) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul LPositive.le]
    congr 1
    push_cast
    ring
  rw [square, Real.rpow_neg LPositive.le]
  have powerPositive : 0 < L ^ (2 * Cv) := Real.rpow_pos_of_pos LPositive _
  field_simp

end FoldGaussian

/-! ## The per-node bounds of the per-leaf rate -/

section Bounds

/-- The logarithmic exponent of the event costs: the largest of the `{33A}`
tube exponent, `Cv d` (the localization mass), the good `{3}` exponent
`d Cv + 1`, the `{4}`, good `{4}`, `{44}` box exponents and the `{33B}`
leaf-kernel exponent. -/
def eventLossExponentB (d : ℕ) (Cv Cx : ℝ) : ℝ :=
  max (max (((d : ℝ) + 1) * max 0 Cv + 3) (Cv * d))
    (max (max (goodThreeLogExponent d Cv) (fourLogExponent d Cx Cv))
      (max (goodFourLogExponent d Cx Cv)
        (max (goodFortyFourLogExponent d Cx Cv) (max (leafKernelMassLogExponent d Cv) 0))))

/-- The constant of the event costs, fixed before `ε`. -/
def eventLossConstantB (d : ℕ) (gamma0 tau : ℝ) : ℝ :=
  1 + tau * localizationConstantB d gamma0 + 6 * localizationConstantB d gamma0 +
    goodThreeConstant d * (1 + tau) + Real.exp (2 * gamma0)

theorem goodThreeConstant_nonnegB (d : ℕ) : 0 ≤ goodThreeConstant d := by
  unfold goodThreeConstant
  have := goodThreePieceConstant_nonneg d
  positivity

theorem eventLossExponentB_nonneg (d : ℕ) (Cv Cx : ℝ) : 0 ≤ eventLossExponentB d Cv Cx :=
  le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_max_right _ _))))

theorem one_le_eventLossConstantB (d : ℕ) {gamma0 tau : ℝ} (gamma0Positive : 0 < gamma0)
    (tauNonneg : 0 ≤ tau) : 1 ≤ eventLossConstantB d gamma0 tau := by
  unfold eventLossConstantB
  have cL := localizationConstantB_nonneg d gamma0Positive
  have exp := (Real.exp_pos (2 * gamma0)).le
  have good := mul_nonneg (goodThreeConstant_nonnegB d) (by linarith : (0 : ℝ) ≤ 1 + tau)
  nlinarith [mul_nonneg tauNonneg cL]

private theorem weighted_finishB {w cost : ℝ≥0∞} {a c₁ L K K₁ g f : ℝ}
    (cost_le : cost ≤ ENNReal.ofReal (a * L ^ K * g))
    (weight : w * ENNReal.ofReal g ≤ ENNReal.ofReal f)
    (aNonneg : 0 ≤ a) (a_le : a ≤ c₁) (logOne : 1 ≤ L) (K_le : K ≤ K₁) :
    w * cost ≤ ENNReal.ofReal (c₁ * L ^ K₁) * ENNReal.ofReal f := by
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have power : a * L ^ K ≤ c₁ * L ^ K₁ :=
    mul_le_mul a_le (Real.rpow_le_rpow_of_exponent_le logOne K_le)
      (Real.rpow_nonneg LPositive.le _) (aNonneg.trans a_le)
  calc
    w * cost ≤ w * ENNReal.ofReal (a * L ^ K * g) := mul_le_mul' le_rfl cost_le
    _ = ENNReal.ofReal (a * L ^ K) * (w * ENNReal.ofReal g) := by
      rw [ENNReal.ofReal_mul (mul_nonneg aNonneg (Real.rpow_nonneg LPositive.le _))]
      ring
    _ ≤ ENNReal.ofReal (c₁ * L ^ K₁) * ENNReal.ofReal f :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal power) weight

private theorem weight_le_one_mulB {w g : ℝ} (wOne : w ≤ 1) :
    ENNReal.ofReal w * ENNReal.ofReal g ≤ ENNReal.ofReal g :=
  (mul_le_mul' (ENNReal.ofReal_le_one.mpr wOne) le_rfl).trans_eq (one_mul _)

private theorem weight_le_far_mulB {w far g : ℝ} (wFar : w ≤ far) (farNonneg : 0 ≤ far) :
    ENNReal.ofReal w * ENNReal.ofReal g ≤ ENNReal.ofReal (far * g) := by
  rw [ENNReal.ofReal_mul farNonneg]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal wFar) le_rfl

/-! ### The cost values at the fold parameter -/

section CostValues

variable {d : ℕ} {epsilon gamma0 Cv : ℝ}

private theorem localization_foldB (gamma0Positive : 0 < gamma0)
    (logOne : 1 ≤ |Real.log epsilon|) :
    collisionLocalizationMass (gamma0 * |Real.log epsilon| ^ (-(2 * Cv))) d =
      ENNReal.ofReal (localizationConstantB d gamma0 * |Real.log epsilon| ^ (Cv * d)) :=
  collisionLocalizationMass_fold_eq d gamma0Positive (zero_lt_one.trans_le logOne)

theorem literalThree_cost_leB (gamma0Positive : 0 < gamma0) (logOne : 1 ≤ |Real.log epsilon|)
    {tau : ℝ} (tauNonneg : 0 ≤ tau) :
    ENNReal.ofReal tau * collisionLocalizationMass (gamma0 * |Real.log epsilon| ^ (-(2 * Cv))) d ≤
      ENNReal.ofReal (tau * localizationConstantB d gamma0 * |Real.log epsilon| ^ (Cv * d) * 1) := by
  rw [localization_foldB gamma0Positive logOne, ← ENNReal.ofReal_mul tauNonneg]
  apply le_of_eq
  congr 1
  ring

theorem timesNear_cost_leB (gamma0Positive : 0 < gamma0) (logOne : 1 ≤ |Real.log epsilon|)
    (positive : 0 < epsilon) :
    timesNearCostB d epsilon (gamma0 * |Real.log epsilon| ^ (-(2 * Cv))) ≤
      ENNReal.ofReal (4 * localizationConstantB d gamma0 * |Real.log epsilon| ^ (Cv * d) *
        epsilon ^ RawIncidence.upsilon d) := by
  unfold timesNearCostB
  rw [localization_foldB gamma0Positive logOne, Section92ActualIsolatedGoodEventMass.farThreshold_eq,
    ← ENNReal.ofReal_mul (by have := Real.rpow_nonneg positive.le (RawIncidence.upsilon d); positivity)]
  apply le_of_eq
  congr 1
  ring

theorem thirtyThreeA_cost_leB (gamma0Positive : 0 < gamma0) (logOne : 1 ≤ |Real.log epsilon|)
    (positive : 0 < epsilon) {K₁ : ℝ}
    (tubeExponent : ((d : ℝ) + 1) * max 0 Cv + 3 ≤ K₁) (localExponent : Cv * d ≤ K₁) :
    thirtyThreeACostB d epsilon (gamma0 * |Real.log epsilon| ^ (-(2 * Cv))) Cv ≤
      ENNReal.ofReal ((1 + 2 * localizationConstantB d gamma0) * |Real.log epsilon| ^ K₁ *
        epsilon ^ RawIncidence.upsilon d) := by
  unfold thirtyThreeACostB
  have far := Real.rpow_nonneg positive.le (RawIncidence.upsilon d)
  have LPositive : 0 < |Real.log epsilon| := zero_lt_one.trans_le logOne
  have cL := localizationConstantB_nonneg d gamma0Positive
  have tube := Real.rpow_le_rpow_of_exponent_le logOne tubeExponent
  have local' := Real.rpow_le_rpow_of_exponent_le logOne localExponent
  have tubeNonneg := Real.rpow_nonneg LPositive.le (((d : ℝ) + 1) * max 0 Cv + 3)
  have localNonneg := Real.rpow_nonneg LPositive.le (Cv * d)
  rw [localization_foldB gamma0Positive logOne, Section92ActualIsolatedGoodEventMass.farThreshold_eq,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left tube far,
    mul_le_mul_of_nonneg_left local' (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) far) cL)]

theorem goodThreeRate_cost_leB (positive : 0 < epsilon) {tau : ℝ} (tauNonneg : 0 ≤ tau) :
    goodThreeRateB d Cv epsilon tau ≤
      ENNReal.ofReal (goodThreeConstant d * (1 + tau) *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv * epsilon ^ RawIncidence.upsilon d) := by
  unfold goodThreeRateB
  have far := Real.rpow_nonneg positive.le (RawIncidence.upsilon d)
  have power := Real.rpow_nonneg (abs_nonneg (Real.log epsilon)) (goodThreeLogExponent d Cv)
  have constant := goodThreeConstant_nonnegB d
  rw [show (1 : ℝ≥0∞) + ENNReal.ofReal tau = ENNReal.ofReal (1 + tau) by
      rw [ENNReal.ofReal_add zero_le_one tauNonneg, ENNReal.ofReal_one],
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

theorem goodThreeOther_cost_leB (gamma0Positive : 0 < gamma0) (logOne : 1 ≤ |Real.log epsilon|)
    (positive : 0 < epsilon) {tau K₁ : ℝ} (tauNonneg : 0 ≤ tau)
    (goodExponent : goodThreeLogExponent d Cv ≤ K₁) (localExponent : Cv * d ≤ K₁) :
    goodThreeOtherCostB d Cv epsilon tau (gamma0 * |Real.log epsilon| ^ (-(2 * Cv))) ≤
      ENNReal.ofReal ((goodThreeConstant d * (1 + tau) + tau * localizationConstantB d gamma0) *
        |Real.log epsilon| ^ K₁ * epsilon ^ RawIncidence.upsilon d) := by
  unfold goodThreeOtherCostB
  have far := Real.rpow_nonneg positive.le (RawIncidence.upsilon d)
  have LPositive : 0 < |Real.log epsilon| := zero_lt_one.trans_le logOne
  have cL := localizationConstantB_nonneg d gamma0Positive
  have constant := goodThreeConstant_nonnegB d
  have goodPower := Real.rpow_le_rpow_of_exponent_le logOne goodExponent
  have localPower := Real.rpow_le_rpow_of_exponent_le logOne localExponent
  have goodNonneg := Real.rpow_nonneg LPositive.le (goodThreeLogExponent d Cv)
  have localNonneg := Real.rpow_nonneg LPositive.le (Cv * d)
  refine (add_le_add (goodThreeRate_cost_leB positive tauNonneg) le_rfl).trans ?_
  rw [localization_foldB gamma0Positive logOne, ← ENNReal.ofReal_mul tauNonneg,
    Section92ActualIsolatedGoodEventMass.farThreshold_eq, ← ENNReal.ofReal_mul far,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have first := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left goodPower (mul_nonneg constant (by linarith : (0 : ℝ) ≤ 1 + tau)))
    far
  have second := mul_le_mul_of_nonneg_left localPower (mul_nonneg (mul_nonneg far tauNonneg) cL)
  nlinarith

theorem thirtyThreeB_cost_leB (logOne : 1 ≤ |Real.log epsilon|) (positive : 0 < epsilon) :
    ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cv) *
      ENNReal.ofReal (Real.exp (gamma0 * |Real.log epsilon| ^ (-(2 * Cv)) *
        (2 * (|Real.log epsilon| ^ Cv) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (2 * gamma0) * |Real.log epsilon| ^ leafKernelMassLogExponent d Cv *
        epsilon ^ RawIncidence.upsilon d) := by
  rw [thirtyThreeB_debt_fold_eq (zero_lt_one.trans_le logOne),
    ← ENNReal.ofReal_mul (by
      have := Real.rpow_nonneg positive.le (RawIncidence.upsilon d)
      have := Real.rpow_nonneg (zero_lt_one.trans_le logOne).le (leafKernelMassLogExponent d Cv)
      positivity)]
  apply le_of_eq
  congr 1
  ring

end CostValues

/-! ### The factor and the gain weight of a block -/

section BlockFactors

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

-- copy of the private not_isFour_of_isThree in Section92ActualWordComponentFactor
private theorem not_isFour_of_isThreeB {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsFour := by
  obtain ⟨n, hn, deg3⟩ := three
  rintro ⟨m, hm, deg4⟩
  have same : n = m := by
    have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
    rw [hm] at member
    exact Finset.mem_singleton.mp member
  subst same
  omega

theorem prefixBlockFactorB_of_block (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B) :
    prefixBlockFactorB output leaf select n = blockFactorB output leaf B := by
  unfold prefixBlockFactorB
  rw [block]
  rfl

theorem prefixGainWeightB_of_block (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B) :
    prefixGainWeightB output leaf select n = blockGainWeightB output leaf B := by
  unfold prefixGainWeightB
  rw [block]
  rfl

/-- **A gain-marked block pays `ε^υ`**: the gain weight of a block that is not
a `{2}` block, whose component carries an initial-gain mark, is at most
`ε^υ`. -/
theorem blockGainWeightB_le_far (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (B : BlockB (output.word.target leaf.1).incidence) (notTwo : B.tag ≠ .two)
    (gain : BlockGainMarkedB output leaf B) :
    blockGainWeightB output leaf B ≤ epsilon ^ RawIncidence.upsilon d := by
  obtain ⟨X, lookup, marked⟩ := gain
  unfold blockGainWeightB componentGainWeightCore
  rw [ite_eq_right notTwo, lookup]
  simp only [Option.elim_some]
  unfold InitialGainAllocation.weight
  have nonempty := (InitialGainAllocation.hasGainAt_iff_nonempty _ _).mp marked
  have farNonneg : 0 ≤ initialLinkFarFactor d epsilon := (initialLinkFarFactor_pos positive).le
  have farLe : initialLinkFarFactor d epsilon ≤ 1 :=
    Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
  exact (pow_le_pow_of_le_one farNonneg farLe (Finset.card_pos.mpr nonempty)).trans_eq
    (pow_one _)

/-- The (9.78) factor of a `{3}` component: `ε^υ` when good, else `1`. -/
theorem componentFactorCore_of_threeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X) (three : X.IsThree) :
    componentFactorCore output leaf i =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X
        then epsilon ^ RawIncidence.upsilon d else 1) := by
  classical
  simp only [componentFactorCore, lookup, RawIncidence.GoodnessContext.IsBad]
  rw [ite_eq_right (not_isFour_of_isThreeB three), mul_one]

end BlockFactors

/-! ### The unit and loss nodes -/

section NodeBounds

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A unit node costs at most `1`**: a `{2}` block or a selected `{3}` block
is peeled by a node of literal cost `1`. -/
theorem eventCostB_unitB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) :
    ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf select n →
        eventCostB p output leaf select noTwo gamma Cv M Cx n ≤ 1 := by
  intro n below unit
  have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length := by omega
  have reverseBelow :
      n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  obtain ⟨B, block⟩ : ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? =
      some B := ⟨_, List.getElem?_eq_getElem reverseBelow⟩
  have isUnit : BlockUnitB B := by
    by_contra notUnit
    exact unit ⟨B, block, notUnit⟩
  rw [eventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block]
  unfold blockEventCostB
  rcases isUnit with two | ⟨three, selected⟩
  · have notThree : ¬ (B.tag = .three ∧ B.select = false) := fun h => by
      rw [two] at h
      exact absurd h.1 (by decide)
    have notIsolated : ¬ B.tag = .isolated := by
      rw [two]
      decide
    rw [ite_eq_right notThree, ite_eq_right notIsolated]
    exact (literal_cost_of_twoB p output leaf select noTwo gamma (fun _ => 0) Cv M n more B block
      two).le
  · have notThree : ¬ (B.tag = .three ∧ B.select = false) := fun h => by
      rw [selected] at h
      exact absurd h.2 (by decide)
    have notIsolated : ¬ B.tag = .isolated := by
      rw [three]
      decide
    rw [ite_eq_right notThree, ite_eq_right notIsolated]
    exact (literal_cost_of_selectedB p output leaf select noTwo gamma (fun _ => 0) Cv M n more B
      block three selected).le

/-- **A loss node, weighted by the gain weight of its block, costs at most
`c₁ |log ε|^K₁` times the (9.78) factor of its block**, at the fold parameter
`γ = γ₀ |log ε|^(-2 Cv)` and the `{33B}` node mass `M = ε^υ |log ε|^K` of
Proposition 9.3(2). The constants `c₁ = eventLossConstantB d γ₀ τ` and
`K₁ = eventLossExponentB d Cv Cx` are fixed before `ε`; the only condition
on `ε` is `1 ≤ |log ε|`. -/
theorem eventCostB_lossB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma0 : ℝ) (gamma0Positive : 0 < gamma0) (Cv Cx : ℝ)
    (logOne : 1 ≤ |Real.log p.epsilon|) :
    ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf select n →
        ENNReal.ofReal (prefixGainWeightB output leaf select n) *
            eventCostB p output leaf select noTwo (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)))
              Cv (p.epsilon ^ RawIncidence.upsilon d *
                |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) Cx n ≤
          ENNReal.ofReal (eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
              |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) *
            ENNReal.ofReal (prefixBlockFactorB output leaf select n) := by
  intro n below loss
  obtain ⟨B, block, notUnit⟩ := loss
  have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length := by omega
  have positive := p.epsilon_positive
  have small : p.epsilon ≤ 1 := p.epsilon_lt_one.le
  have far : 0 ≤ p.epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have tauNonneg : 0 ≤ (input.tau.1 : ℝ) := NNReal.coe_nonneg _
  have cL := localizationConstantB_nonneg d gamma0Positive
  have goodNonneg := mul_nonneg (goodThreeConstant_nonnegB d)
    (by linarith : (0 : ℝ) ≤ 1 + (input.tau.1 : ℝ))
  have expNonneg := (Real.exp_pos (2 * gamma0)).le
  have tauLocal := mul_nonneg tauNonneg cL
  -- the constant
  have c_tau : (input.tau.1 : ℝ) * localizationConstantB d gamma0 ≤
      eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
    unfold eventLossConstantB
    linarith
  have c_near : 4 * localizationConstantB d gamma0 ≤
      eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
    unfold eventLossConstantB
    linarith
  have c_pair : 1 + 2 * localizationConstantB d gamma0 ≤
      eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
    unfold eventLossConstantB
    linarith
  have c_good : goodThreeConstant d * (1 + (input.tau.1 : ℝ)) +
        (input.tau.1 : ℝ) * localizationConstantB d gamma0 ≤
      eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
    unfold eventLossConstantB
    linarith
  have c_one : (1 : ℝ) ≤ eventLossConstantB d gamma0 (input.tau.1 : ℝ) :=
    one_le_eventLossConstantB d gamma0Positive tauNonneg
  have c_exp : Real.exp (2 * gamma0) ≤ eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
    unfold eventLossConstantB
    linarith
  -- the exponent
  have k_tube : ((d : ℝ) + 1) * max 0 Cv + 3 ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_left (le_max_left _ _)
  have k_local : Cv * d ≤ eventLossExponentB d Cv Cx := le_max_of_le_left (le_max_right _ _)
  have k_good : goodThreeLogExponent d Cv ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have k_four : fourLogExponent d Cx Cv ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have k_goodFour : goodFourLogExponent d Cx Cv ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have k_fortyFour : goodFortyFourLogExponent d Cx Cv ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have k_leaf : leafKernelMassLogExponent d Cv ≤ eventLossExponentB d Cv Cx :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _))))
  -- the weight, the factor and the cost of the block
  have wOne := prefixGainWeightB_le_one output leaf select positive small n
  rw [prefixGainWeightB_of_block output leaf select n B block] at wOne ⊢
  rw [prefixBlockFactorB_of_block output leaf select n B block,
    eventCostB_of_block p output leaf select noTwo _ Cv _ Cx n B block]
  obtain ⟨X, lookup, inX⟩ := mem_refinePlanB select _ B (mem_plan_of_reverse_getElem? _ n B block)
  have same : ∀ X', (outputMolecule output.word leaf)[B.source]? = some X' → X' = X :=
    fun X' h => Option.some.inj (h.symm.trans lookup)
  have notTwo : B.tag ≠ .two := fun h => notUnit (Or.inl h)
  unfold blockEventCostB
  by_cases three : B.tag = .three ∧ B.select = false
  · rw [ite_eq_left three, three_block_factorB_unselected output leaf three.1 three.2]
    obtain ⟨-, shape⟩ := refineComponentB_three inX three.1
    by_cases pair : BlockThirtyThreeAB output leaf B
    · rw [ite_eq_left pair]
      have pairX : X.IsThirtyThreeA := by
        obtain ⟨X', lookup', h⟩ := pair
        rw [same X' lookup'] at h
        exact h
      rw [componentFactorCore_of_thirtyThreeA output leaf lookup pairX]
      by_cases good : BlockGoodB output leaf B
      · have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X := by
          obtain ⟨X', lookup', h⟩ := good
          rw [same X' lookup'] at h
          exact h
        rw [ite_eq_left good, ite_eq_left goodX]
        exact weighted_finishB (thirtyThreeA_cost_leB gamma0Positive logOne positive k_tube
          k_local) (weight_le_one_mulB wOne) (by linarith) c_pair logOne le_rfl
      · have notGoodX : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X := fun h => good ⟨X, lookup, h⟩
        rw [ite_eq_right good, ite_eq_right notGoodX, literal_cost_of_threeB p output leaf select noTwo _
          (fun _ => 0) Cv _ n more B block three.1 three.2]
        exact weighted_finishB (literalThree_cost_leB gamma0Positive logOne tauNonneg)
          (weight_le_one_mulB wOne) tauLocal c_tau logOne k_local
    · rw [ite_eq_right pair]
      have threeX : X.IsThree := by
        rcases shape with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd ⟨X, lookup, h⟩ pair
      rw [componentFactorCore_of_threeB output leaf lookup threeX]
      by_cases good : BlockGoodB output leaf B
      · have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X := by
          obtain ⟨X', lookup', h⟩ := good
          rw [same X' lookup'] at h
          exact h
        rw [ite_eq_left good, ite_eq_left goodX]
        by_cases near : BlockTimesNearB output leaf B
        · rw [ite_eq_left near]
          exact weighted_finishB (timesNear_cost_leB gamma0Positive logOne positive)
            (weight_le_one_mulB wOne) (by linarith) c_near logOne k_local
        · rw [ite_eq_right near]
          by_cases gain : BlockGainMarkedB output leaf B
          · rw [ite_eq_left gain, literal_cost_of_threeB p output leaf select noTwo _ (fun _ => 0) Cv _
              n more B block three.1 three.2]
            have weight := weight_le_far_mulB (g := 1)
              (blockGainWeightB_le_far output leaf positive small B notTwo gain) far
            rw [mul_one] at weight
            exact weighted_finishB (literalThree_cost_leB gamma0Positive logOne tauNonneg) weight
              tauLocal c_tau logOne k_local
          · rw [ite_eq_right gain]
            exact weighted_finishB (goodThreeOther_cost_leB gamma0Positive logOne positive
              tauNonneg k_good k_local) (weight_le_one_mulB wOne) (by linarith) c_good logOne
              le_rfl
      · have notGoodX : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take B.source) X := fun h => good ⟨X, lookup, h⟩
        rw [ite_eq_right good, ite_eq_right notGoodX, literal_cost_of_threeB p output leaf select noTwo _
          (fun _ => 0) Cv _ n more B block three.1 three.2]
        exact weighted_finishB (literalThree_cost_leB gamma0Positive logOne tauNonneg)
          (weight_le_one_mulB wOne) tauLocal c_tau logOne k_local
  · rw [ite_eq_right three]
    by_cases isolated : B.tag = .isolated
    · rw [ite_eq_left isolated]
      obtain ⟨shapes, -⟩ := refineComponentB_isolated inX isolated
      by_cases four : BlockFourB output leaf B
      · rw [ite_eq_left four, isolated_block_factorB output leaf isolated]
        have fourX : X.IsFour := by
          obtain ⟨X', lookup', h⟩ := four
          rw [same X' lookup'] at h
          exact h
        rw [componentFactorCore_of_four output leaf lookup fourX]
        by_cases goodFree : BlockGoodB output leaf B ∧ ¬ BlockGainMarkedB output leaf B
        · have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
              (goodnessContext input output.word leaf)
              ((outputMolecule output.word leaf).take B.source) X := by
            obtain ⟨X', lookup', h⟩ := goodFree.1
            rw [same X' lookup'] at h
            exact h
          rw [ite_eq_left goodFree, ite_eq_left goodX]
          exact weighted_finishB (a := 1) (K := goodFourLogExponent d Cx Cv)
            (g := p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)))
            (le_of_eq (by unfold goodFourCostB; congr 1; ring)) (weight_le_one_mulB wOne)
            zero_le_one c_one logOne k_goodFour
        · rw [ite_eq_right goodFree]
          by_cases gain : BlockGainMarkedB output leaf B
          · have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
                (goodnessContext input output.word leaf)
                ((outputMolecule output.word leaf).take B.source) X := by
              obtain ⟨X', lookup', marked⟩ := gain
              rw [same X' lookup'] at marked
              exact Or.inr ⟨Or.inr fourX, marked⟩
            rw [ite_eq_left goodX]
            exact weighted_finishB (a := 1) (K := fourLogExponent d Cx Cv)
              (g := p.epsilon ^ (-((d : ℝ) - 1)))
              (le_of_eq (by unfold badFourCostB; congr 1; ring))
              (weight_le_far_mulB (blockGainWeightB_le_far output leaf positive small B notTwo
                gain) far) zero_le_one c_one logOne k_four
          · have notGoodX : ¬ InitialGainGoodness.Component.IsGood
                (inheritedGain output.word leaf) (goodnessContext input output.word leaf)
                ((outputMolecule output.word leaf).take B.source) X :=
              fun h => goodFree ⟨⟨X, lookup, h⟩, gain⟩
            rw [ite_eq_right notGoodX, one_mul]
            exact weighted_finishB (a := 1) (K := fourLogExponent d Cx Cv)
              (g := p.epsilon ^ (-((d : ℝ) - 1)))
              (le_of_eq (by unfold badFourCostB; congr 1; ring)) (weight_le_one_mulB wOne)
              zero_le_one c_one logOne k_four
      · rw [ite_eq_right four]
        have fortyFourX : X.IsFortyFour := shapes.resolve_left (fun h => four ⟨X, lookup, h⟩)
        rw [isolated_block_factorB_of_fortyFour_classified output leaf lookup fortyFourX isolated]
        exact weighted_finishB (a := 1) (K := goodFortyFourLogExponent d Cx Cv)
          (g := p.epsilon ^ RawIncidence.upsilon d)
          (le_of_eq (by unfold fortyFourCostB; congr 1; ring)) (weight_le_one_mulB wOne)
          zero_le_one c_one logOne k_fortyFour
    · rw [ite_eq_right isolated]
      have tag : B.tag = .thirtyThreeB := by
        cases hB : B.tag with
        | two => exact absurd hB notTwo
        | three =>
            cases hS : B.select with
            | false => exact absurd ⟨hB, hS⟩ three
            | true => exact absurd (Or.inr ⟨hB, hS⟩) notUnit
        | isolated => exact absurd hB isolated
        | thirtyThreeB => rfl
      obtain ⟨pairB, -⟩ := refineComponentB_thirtyThreeB inX tag
      rw [thirtyThreeB_block_factorB_classified output leaf lookup pairB tag,
        literal_cost_of_thirtyThreeBB p output leaf select noTwo _ (fun _ => 0) Cv _ n more B
          block tag]
      exact weighted_finishB (thirtyThreeB_cost_leB logOne positive) (weight_le_one_mulB wOne)
        expNonneg c_exp logOne k_leaf

end NodeBounds

end Bounds

/-! ## The dispatch at the fold parameter, for the per-leaf rate -/

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The event cost of a leaf at the fold parameter, with everything the
per-leaf rate consumes.** At `γ = γ₀ |log ε|^(-2 Cv)` and the `{33B}` node mass
`M = ε^υ |log ε|^K` (produced from Proposition 9.3(2) and the (9.23) export),
the ONE cost function `eventCostB … ` (it reads no label, choice, orientation,
schedule or angle):

1. is finite;
2. transfers at every node, label, choice, orientation, schedule and angle
   (the input of `actual_word_sector_le_event_costB`);
3. costs at most `1` at every unit node;
4. weighted by the gain weight of its block, costs at most
   `c₁ |log ε|^K₁` times the (9.78) factor of its block at every loss node,
   with `1 ≤ c₁` and `0 ≤ K₁` fixed before `ε`

(3 and 4 are the node hypotheses `unitNodes` and `lossNodes` of
`sector_constant_le_nineEightyOneB`). The four named transfers are the only
open inputs; every threshold on `ε` is explicit. -/
theorem eventCostB_fold_dispatchB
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
    (logOne : 1 ≤ |Real.log p.epsilon|) (smallQuarter : p.epsilon ≤ 1 / 4)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau)
    (smallNonserial : p.epsilon ≤ MixedFixedRootComposition.ThirtyThreeB.nonserialThreshold d)
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (thirtyThreeA : ThirtyThreeATransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv)
    (goodThree : GoodThreeTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv)
    (goodFour : GoodFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx)
    (fortyFour : FortyFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) q ell before highest Cv Cx) :
    let gamma := gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))
    let M := p.epsilon ^ RawIncidence.upsilon d *
      |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv
    let cost := eventCostB p output leaf select noTwo gamma Cv M Cx
    let c₁ := eventLossConstantB d gamma0 (input.tau.1 : ℝ)
    let K₁ := eventLossExponentB d Cv Cx
    1 ≤ c₁ ∧ 0 ≤ K₁ ∧ (∀ j, cost j ≠ ⊤) ∧
    (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more (cost n)) ∧
    (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf select n → cost n ≤ 1) ∧
    (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf select n →
        ENNReal.ofReal (prefixGainWeightB output leaf select n) * cost n ≤
          ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
            ENNReal.ofReal (prefixBlockFactorB output leaf select n)) := by
  intro gamma M cost c₁ K₁
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have gammaPositive : 0 < gamma := mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)
  refine ⟨one_le_eventLossConstantB d gamma0Positive (NNReal.coe_nonneg _),
    eventLossExponentB_nonneg d Cv Cx,
    eventCostB_ne_top p output leaf select noTwo gamma gammaPositive Cv M Cx, ?_,
    eventCostB_unitB p output leaf select noTwo gamma Cv M Cx,
    eventCostB_lossB p output leaf select noTwo gamma0 gamma0Positive Cv Cx logOne⟩
  exact eventCostB_transferB p hd two f0 finite output leaf select noTwo tau_same beta betaPositive
    gamma gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound Cv M Cx
    CvNonneg smallQuarter
    (fun alpha choices orientations schedule theta =>
      thirtyThreeBNodeMass_of_restriction p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
        BqNonnegative solutionBound alpha Cv separated smallLeaf smallNonserial)
    smallFour radiusBound thirtyThreeA goodThree goodFour fortyFour

end Dispatch

end

end Boltzmann.Estimates.Section92ActualEventDispatchB
