module

public import Boltzmann.Estimates.Section92ActualLinkWeightedEventsB

/-!
# The link-weighted dispatch of the extended fold

Locked arXiv:2408.07818v3: Definition 9.4(3a), (3e) (printed pp. 83–84) with
the initial-link branches `(eᵢ, eⱼ) ∈ L` and `(e, e′) ∈ L`, Proposition
9.2(1)–(4) (pp. 77–78), the fold (9.74)–(9.80) and the remark before (9.78)
(pp. 88–89): "in the initial link case corresponding to Proposition 9.2
(3)–(4), we should extract the indicator function `1_{e₁∼in e₂}` from `1_L^ε`
and bound `I_{M_j} ∘ 1_{e₁∼in e₂}` instead."

The unweighted dispatch (`Section92ActualEventDispatchB`) leaves the good
`{3}` and good `{4}` blocks that are good only through an initial link to
named transfers that the unweighted test cannot produce (its link factor was
bounded by one in the payment). This module dispatches the LINK-WEIGHTED fold.

## The link classification of a block

* `BlockEndPairPortsB`, `BlockThreeExternalPortsB`, `BlockFourExternalPortsB`:
  the two ports of Definition 9.4(3a)(ii)–(iii), (3a)(i)–(iii) and (3e)(i) at
  the atom of the block's one-atom component; `…LinkB`: with a goodness link
  (`LinksEdges`) between their edges.
* `ThreeLinkNodeB`: an unselected `{3}` block of a good `{3}` component that is
  not `TimesNear`, not gain-marked, not good through a near end pair, with an
  end-pair or external link; `FourLinkNodeB`: an isolated block of a good
  unmarked `{4}` with an end-pair or external link.
* `LinkWitnessReadsB B l`: two witness ports of the block whose edges read the
  SOURCE link `l` (`LinkReadsB`).
* `LinkAssignmentValidB a`: the node links of the assignment `a`
  (`Section92ActualLinkAssignmentB.LinkAssignmentB`) sit at link nodes whose
  witness reads them, and every link node carries a node link.

## The cost

`linkEventCostB = eventCostB + linkExtraCostB`: the event cost of the
unweighted dispatch, plus `ε^υ · badFourCostB` at a good unmarked `{4}` (the
far part of the link split of a `{4}` costs `ε^υ` times the bad `{4}` box,
Proposition 9.2(4)); at a good `{3}` link node the split costs exactly
`goodThreeOtherCostB = goodThreeRateB + ε^υ · τ · L(γ)`.

## The weighted transfers

`linkEventCostB_weighted_transferB`: at every node, label, choice,
orientation, schedule and angle, the weighted transfer from `a.weight n` to
`a.weight (n + 1)` with cost `linkEventCostB … n`:

* at a `{3}` link node the link split with the position-pair event of the end
  pair (derived) or the external position event (given the chart premise
  `ThreeExternalSlotsB`), and the literal default;
* at a `{4}` link node the link split with the near transfer
  `FourLinkNearTransfersB` (Proposition 9.2(2), supplied with slot data by
  `four_link_near_of_pair_slotsB`, `four_link_near_of_external_slotsB`) and the
  bad `{4}` box default;
* at every other node the uniform transfers of the unweighted dispatch:
  derived (literal, `TimesNear`, good end pair, bad `{4}` box) or the named
  uniform transfers `ThirtyThreeAUniformTransfersB`,
  `GoodThreeOtherUniformTransfersB` (a good `{3}` only through the external
  position), `GoodFourOtherUniformTransfersB` (a good unmarked `{4}` without a
  link), `FortyFourUniformTransfersB`.

`linkEventCostB_unitB`, `linkEventCostB_lossB`: the node bounds `unitNodes`,
`lossNodes` of `sector_constant_le_nineEightyOneB`, with the loss constant
`2 · eventLossConstantB`: the link-good components now pay their `ε^υ` in
the cost, at the (9.78) factor of their block.

## Nonclaims

The named uniform transfers and the two chart/slot premises of the links are
hypotheses (the port identification of the node's chart and piece slots with
the Definition 9.4 ports is not proved here). The canonical assignment
(`canonicalLinkAssignmentB`) needs that no source link is read at two link
nodes (`LinkReadOnceB`): one link factor pays one `ε^υ`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkDispatchB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventSectorB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB
open Section92ActualIsolatedEventTransfersB Section92ActualIsolatedGoodEventMass
open Section92ActualGoodThreeTransfersB Section92ActualGoodThreeEventParent
open Section92ActualThirtyThreeAFoldEvent Section92ActualThirtyThreeAFoldEventO
open Section92ActualEventDispatchB Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualThirtyThreeBNodeMassB Section92ThirtyThreeBLeafKernelMass
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedEventsB
open scoped ENNReal

noncomputable section

/-! ## The link classification of a block -/

section Classification

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The end pair of Definition 9.4(3a)(ii)–(iii), (3e)(iii)** at the atom of
the block's one-atom component: two different end ports, non-serial at an O
atom. -/
def BlockEndPairPortsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence)
    (e e' : (output.word.target leaf.1).incidence.Port) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧ X.EndPairAt a e e'

/-- **The external pair of Definition 9.4(3a)(i)–(iii)**: a free end `e` at the
atom of the block's `{3}` component, not serial with its fixed end at an O
atom, and a free end or bond `e'` at an atom of an earlier component. -/
def BlockThreeExternalPortsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence)
    (e e' : (output.word.target leaf.1).incidence.Port) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧
      ∃ e1, X.IsFixedPort e1 ∧ (output.word.target leaf.1).incidence.portAtom e1 = a ∧
        (∃ n', RawIncidence.GoodnessContext.EarlierLivePort
          ((outputMolecule output.word leaf).take B.source) n' e') ∧
        X.IsFreePort e ∧ (output.word.target leaf.1).incidence.portAtom e = a ∧
        ((output.word.target leaf.1).incidence.atomKind a = .O →
          ¬ (output.word.target leaf.1).incidence.SerialPortsAt e e1)

/-- **The external pair of Definition 9.4(3e)(i)**: a free end `e` at the atom
of the block's `{4}` component and a free end or bond `e'` at an atom of an
earlier component. -/
def BlockFourExternalPortsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence)
    (e e' : (output.word.target leaf.1).incidence.Port) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧
      (∃ n', RawIncidence.GoodnessContext.EarlierLivePort
        ((outputMolecule output.word leaf).take B.source) n' e') ∧
      X.IsFreePort e ∧ (output.word.target leaf.1).incidence.portAtom e = a

/-- The end-pair link branch `(eᵢ, eⱼ) ∈ L`. -/
def BlockEndPairLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ e e', BlockEndPairPortsB output leaf B e e' ∧
    RawIncidence.LinksEdges (goodnessContext input output.word leaf).links
      ((output.word.target leaf.1).incidence.portEdge e)
      ((output.word.target leaf.1).incidence.portEdge e')

/-- The external link branch `(e, e′) ∈ L` of a `{3}` (Definition 9.4(3a)(i)). -/
def BlockThreeExternalLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ e e', BlockThreeExternalPortsB output leaf B e e' ∧
    RawIncidence.LinksEdges (goodnessContext input output.word leaf).links
      ((output.word.target leaf.1).incidence.portEdge e)
      ((output.word.target leaf.1).incidence.portEdge e')

/-- The external link branch `(e, e′) ∈ L` of a `{4}` (Definition 9.4(3e)(i)). -/
def BlockFourExternalLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ e e', BlockFourExternalPortsB output leaf B e e' ∧
    RawIncidence.LinksEdges (goodnessContext input output.word leaf).links
      ((output.word.target leaf.1).incidence.portEdge e)
      ((output.word.target leaf.1).incidence.portEdge e')

/-- **A `{3}` link node**: an unselected `{3}` block of a good `{3}` component
that is not `TimesNear`, carries no initial-gain mark and is not good through
a near end pair, with an end-pair or external link. -/
def ThreeLinkNodeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  B.tag = .three ∧ B.select = false ∧ ¬ BlockThirtyThreeAB output leaf B ∧
    BlockGoodB output leaf B ∧ ¬ BlockTimesNearB output leaf B ∧
    ¬ BlockGainMarkedB output leaf B ∧ ¬ BlockPairNearB output leaf B ∧
    (BlockEndPairLinkB output leaf B ∨ BlockThreeExternalLinkB output leaf B)

/-- **A `{4}` link node**: an isolated block of a good `{4}` without an
initial-gain mark, with an end-pair or external link. -/
def FourLinkNodeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  B.tag = .isolated ∧ BlockFourB output leaf B ∧ BlockGoodB output leaf B ∧
    ¬ BlockGainMarkedB output leaf B ∧
    (BlockEndPairLinkB output leaf B ∨ BlockFourExternalLinkB output leaf B)

/-- A link node: a `{3}` or a `{4}` link node. -/
def LinkNodeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ThreeLinkNodeB output leaf B ∨ FourLinkNodeB output leaf B

/-- **Two witness ports of the block read the source link `l`**: an end pair,
an external pair of a `{3}` block or an external pair of an isolated block,
whose two edges read `l` (`LinkReadsB`). -/
def LinkWitnessReadsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence)
    (l : source.molecule.data.incidence.Link) : Prop :=
  ∃ e e', (BlockEndPairPortsB output leaf B e e' ∨
      (B.tag = .three ∧ BlockThreeExternalPortsB output leaf B e e') ∨
      (B.tag = .isolated ∧ BlockFourExternalPortsB output leaf B e e')) ∧
    LinkReadsB output leaf l ((output.word.target leaf.1).incidence.portEdge e)
      ((output.word.target leaf.1).incidence.portEdge e')

/-- **Every link node has a link read by its witness** (the translation of the
goodness link to a source link, `exists_linkReadsB_of_linksEdges`). -/
theorem exists_linkWitnessReadsB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (B : BlockB (output.word.target leaf.1).incidence)
    (node : LinkNodeB output leaf B) :
    ∃ l : source.molecule.data.incidence.Link, LinkWitnessReadsB output leaf B l := by
  rcases node with ⟨three, -, -, -, -, -, -, endPair | external⟩ |
    ⟨isolated, -, -, -, endPair | external⟩
  · obtain ⟨e, e', ports, linked⟩ := endPair
    obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
    exact ⟨l, e, e', Or.inl ports, reads⟩
  · obtain ⟨e, e', ports, linked⟩ := external
    obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
    exact ⟨l, e, e', Or.inr (Or.inl ⟨three, ports⟩), reads⟩
  · obtain ⟨e, e', ports, linked⟩ := endPair
    obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
    exact ⟨l, e, e', Or.inl ports, reads⟩
  · obtain ⟨e, e', ports, linked⟩ := external
    obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linked
    exact ⟨l, e, e', Or.inr (Or.inr ⟨isolated, ports⟩), reads⟩

/-- **A valid link assignment**: every node link sits at a link node whose
witness reads it, and every link node carries a node link. -/
structure LinkAssignmentValidB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (a : LinkAssignmentB output leaf select) : Prop where
  /-- Every node link is consumed at a link node whose witness reads it. -/
  atLinkNodes : ∀ l ∈ a.nodeLinks, ∃ B,
    (refinePlanB select (outputMolecule output.word leaf)).reverse[a.node l]? = some B ∧
      LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l
  /-- Every link node consumes a node link. -/
  covers : ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
    ∀ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
      LinkNodeB output leaf B → ∃ l ∈ a.nodeLinks, a.node l = n

end Classification

/-! ## The canonical assignment -/

section Canonical

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **No source link is read at two link nodes** of the leaf: the condition
under which one link factor pays the `ε^υ` of one link-good component. -/
def LinkReadOnceB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : Prop :=
  ∀ (n m : ℕ) (B B' : BlockB (output.word.target leaf.1).incidence)
    (l : source.molecule.data.incidence.Link),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    (refinePlanB select (outputMolecule output.word leaf)).reverse[m]? = some B' →
    LinkNodeB output leaf B → LinkNodeB output leaf B' →
    LinkWitnessReadsB output leaf B l → LinkWitnessReadsB output leaf B' l → n = m

/-- The link chosen at index `n`: a source link read by the witness of a link
node at `n`, if `n` is a link node. -/
def chosenLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) : Option source.molecule.data.incidence.Link :=
  if h : ∃ (l : source.molecule.data.incidence.Link) (B : BlockB (output.word.target leaf.1).incidence),
      (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B ∧
        LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l then
    some (Classical.choose h)
  else none

theorem chosenLinkB_spec (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {n : ℕ} {l : source.molecule.data.incidence.Link}
    (chosen : chosenLinkB output leaf select n = some l) :
    ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B ∧
      LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l := by
  unfold chosenLinkB at chosen
  split_ifs at chosen with h
  · have same := Option.some.inj chosen
    subst same
    exact Classical.choose_spec h

theorem chosenLinkB_isSome (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {n : ℕ} {B : BlockB (output.word.target leaf.1).incidence}
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : LinkNodeB output leaf B) :
    ∃ l, chosenLinkB output leaf select n = some l := by
  obtain ⟨l, reads⟩ := exists_linkWitnessReadsB output leaf B node
  have h : ∃ (l : source.molecule.data.incidence.Link)
      (B : BlockB (output.word.target leaf.1).incidence),
      (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B ∧
        LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l := ⟨l, B, block, node, reads⟩
  exact ⟨Classical.choose h, by unfold chosenLinkB; rw [dite_eq_left h]⟩

/-- **The canonical link assignment of a leaf**: at every link node below the
terminal index the chosen link (`chosenLinkB`), no terminal link; each chosen link sits at the
node that chose it. With `LinkReadOnceB` it is valid
(`canonicalLinkAssignmentB_valid`). -/
def canonicalLinkAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : LinkAssignmentB output leaf select where
  nodeLinks := Finset.univ.filter fun l =>
    ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      chosenLinkB output leaf select n = some l
  node := fun l =>
    if h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l then Classical.choose h else 0
  terminalLinks := ∅
  disjoint := Finset.disjoint_empty_right _
  unique := by
    intro l member l' member' same
    obtain ⟨n, below, chosen⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨n', below', chosen'⟩ := (Finset.mem_filter.mp member').2
    have h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l := ⟨n, below, chosen⟩
    have h' : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l' := ⟨n', below', chosen'⟩
    rw [dite_eq_left h, dite_eq_left h'] at same
    have spec := (Classical.choose_spec h).2
    have spec' := (Classical.choose_spec h').2
    rw [same] at spec
    rw [spec] at spec'
    exact Option.some.inj spec'
  beforeTerminal := by
    intro l member
    obtain ⟨n, below, chosen⟩ := (Finset.mem_filter.mp member).2
    have h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l := ⟨n, below, chosen⟩
    simp only [dite_eq_left h]
    exact (Classical.choose_spec h).1

/-- **The canonical assignment is valid** when no source link is read at two
link nodes. -/
theorem canonicalLinkAssignmentB_valid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (once : LinkReadOnceB output leaf select) :
    LinkAssignmentValidB output leaf select (canonicalLinkAssignmentB output leaf select) := by
  constructor
  · intro l member
    obtain ⟨n, below, chosen⟩ := (Finset.mem_filter.mp member).2
    have h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l := ⟨n, below, chosen⟩
    change ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[
        (if h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
          chosenLinkB output leaf select n = some l then Classical.choose h else 0)]? = some B ∧
      LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l
    rw [dite_eq_left h]
    exact chosenLinkB_spec output leaf select (Classical.choose_spec h).2
  · intro n below B block node
    obtain ⟨l, chosen⟩ := chosenLinkB_isSome output leaf select block node
    have h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l := ⟨n, below, chosen⟩
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, below, chosen⟩, ?_⟩
    change (if h : ∃ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        chosenLinkB output leaf select n = some l then Classical.choose h else 0) = n
    rw [dite_eq_left h]
    obtain ⟨B', block', node', reads'⟩ := chosenLinkB_spec output leaf select
      (Classical.choose_spec h).2
    obtain ⟨B'', block'', node'', reads''⟩ := chosenLinkB_spec output leaf select chosen
    exact once _ _ B' B'' l block' block'' node' node'' reads' reads''

end Canonical

/-! ## The cost of the link-weighted dispatch -/

section Cost

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The extra cost of a block**: `ε^υ · badFourCostB` at a good `{4}`
without an initial-gain mark (the far part of its link split), `0` otherwise. -/
def blockLinkExtraCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (Cx Cv : ℝ) (B : BlockB (output.word.target leaf.1).incidence) : ℝ≥0∞ :=
  if B.tag = .isolated ∧ BlockFourB output leaf B ∧ BlockGoodB output leaf B ∧
      ¬ BlockGainMarkedB output leaf B then
    ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * badFourCostB d p.epsilon Cx Cv
  else 0

/-- **The cost of the link-weighted dispatch**: the event cost of the
unweighted dispatch plus the extra cost of the block of the node. -/
def linkEventCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) (n : ℕ) : ℝ≥0∞ :=
  eventCostB p output leaf select noTwo gamma Cv M Cx n +
    ((refinePlanB select (outputMolecule output.word leaf)).reverse[n]?).elim 0
      (blockLinkExtraCostB p output leaf Cx Cv)

theorem linkEventCostB_of_block (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) (n : ℕ) (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B) :
    linkEventCostB p output leaf select noTwo gamma Cv M Cx n =
      blockEventCostB p output leaf select noTwo gamma Cv M Cx n B +
        blockLinkExtraCostB p output leaf Cx Cv B := by
  unfold linkEventCostB
  rw [eventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block, block]
  rfl

theorem blockLinkExtraCostB_ne_top (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (Cx Cv : ℝ) (B : BlockB (output.word.target leaf.1).incidence) :
    blockLinkExtraCostB p output leaf Cx Cv B ≠ ⊤ := by
  unfold blockLinkExtraCostB badFourCostB
  split_ifs
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The cost of the link-weighted dispatch is finite. -/
theorem linkEventCostB_ne_top (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (Cv M Cx : ℝ) (n : ℕ) :
    linkEventCostB p output leaf select noTwo gamma Cv M Cx n ≠ ⊤ := by
  unfold linkEventCostB
  refine ENNReal.add_ne_top.mpr ⟨eventCostB_ne_top p output leaf select noTwo gamma gammaPositive
    Cv M Cx n, ?_⟩
  cases (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? with
  | none => exact ENNReal.zero_ne_top
  | some B => exact blockLinkExtraCostB_ne_top p output leaf Cx Cv B

end Cost

/-! ## The named uniform transfers and the slot premises of the links -/

section Named

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Named uniform transfer: the `{3}` node of a good `{33A}` pair** (the
uniform form of `ThirtyThreeATransfersB`). -/
def ThirtyThreeAUniformTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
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
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (thirtyThreeACostB d p.epsilon gamma Cv)

/-- **Named uniform transfer: a good `{3}` only through the external position
condition** (no `TimesNear` window, no initial-gain mark, no near end pair,
no link), with the cost `goodThreeOtherCostB`. -/
def GoodThreeOtherUniformTransfersB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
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
    ¬ BlockEndPairLinkB output leaf B → ¬ BlockThreeExternalLinkB output leaf B →
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma)

/-- **Named uniform transfer: a good `{4}` without an initial-gain mark and
without a link** (the (9.16) pair or external position events). -/
def GoodFourOtherUniformTransfersB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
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
    ¬ BlockGainMarkedB output leaf B → ¬ BlockEndPairLinkB output leaf B →
    ¬ BlockFourExternalLinkB output leaf B →
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (goodFourCostB d p.epsilon Cx Cv)

/-- **Named uniform transfer: a `{44}`** (the uniform form of
`FortyFourTransfersB`). -/
def FortyFourUniformTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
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
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (fortyFourCostB d p.epsilon Cx Cv)

/-- **The chart premise of an external link of a `{3}`** (Definition 9.4(3a)(ii)
read on the chart of the node): the prefix port `P₁` of the free end `e` of the
component at the site of the kept `{3}` node is not the fixed chart slot, and
at an O atom not serial with it. This is the identification of the
component's fixed end with the fixed slot of the node's chart; it is not
proved here. -/
def ThreeExternalSlotsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) : Prop :=
  ∀ (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    B.tag = .three → B.select = false →
    ∀ e e' : (output.word.target leaf.1).incidence.Port,
      BlockThreeExternalPortsB output leaf B e e' →
    ∀ (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom),
      KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more) site →
    ∀ (P₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁ = e →
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₁ =
        site →
      (∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
          n).data.incidence.atomKind site = .C)
        (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
            n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
        (geometry : ActualMixedNormalAngularPrefix.CGeometry
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data site),
        actualPrefixNodeB output leaf select noTwo n more =
          PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
        P₁ ≠ cSlotPort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full kind shape geometry
          0) ∧
      (∀ (child : MoleculeData)
        (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          child)
        (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
            n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
            Finset.univ),
        deletion.site.atom = site →
        actualPrefixNodeB output leaf select noTwo n more =
          PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
        P₁ ≠ oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full
            shape 0 ∧
          ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SerialPortsAt
            P₁ (oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).full shape 0))

/-- **The near transfer of a link of a `{4}`** (Proposition 9.2(2) at the
isolated node): for the two witness ports `e`, `e'` of an isolated `{4}` block
and their prefix ports `P₁`, `P₂`, the weighted transfer of
`H · 1_{|x_P₁ − x_P₂| ≤ ε^(1-υ)}` with the good `{4}` cost, for every
measurable weight `H ≤ 1`. It follows from the slot data of the piece
(`four_link_near_of_pair_slotsB`, `four_link_near_of_external_slotsB`); the
identification of the Definition 9.4 ports with the piece slots is not proved
here. -/
def FourLinkNearTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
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
    B.tag = .isolated → BlockFourB output leaf B →
    ∀ e e' : (output.word.target leaf.1).incidence.Port,
      (BlockEndPairPortsB output leaf B e e' ∨ BlockFourExternalPortsB output leaf B e e') →
    ∀ P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁ = e →
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₂ = e' →
    ∀ H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
        ℝ≥0∞, Measurable H → (∀ original, H original ≤ 1) →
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
        n more (goodFourCostB d p.epsilon Cx Cv)

end Named

/-! ## The prefix atoms of a block and of the earlier components -/

section PrefixAtoms

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Every atom of the block peeled at `n` is an atom of the prefix remainder. -/
theorem prefix_atom_of_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    {x : (output.word.target leaf.1).incidence.Atom} (inBlock : x ∈ B.atoms) :
    ∃ b, (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom b = x := by
  obtain ⟨rest, -, -, image, -, -, -⟩ := actual_prefix_node_peelB output leaf select noTwo n more B
    block
  exact (image x).mp (Finset.mem_union_left _ inBlock)

/-- Every atom of a component listed before the block's component is an atom
of the prefix remainder at the block's node. -/
theorem prefix_atom_of_earlierB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (Y : (output.word.target leaf.1).incidence.CutComponent)
    (earlier : Y ∈ (outputMolecule output.word leaf).take B.source)
    {x : (output.word.target leaf.1).incidence.Atom} (inY : x ∈ Y.atoms) :
    ∃ b, (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom b = x := by
  obtain ⟨rest, -, -, image, restEq, -, -⟩ := actual_prefix_node_peelB output leaf select noTwo n
    more B block
  have remaining : x ∈ rest := by
    rw [restEq]
    exact earlier_atoms_subset_remainingB select (outputMolecule output.word leaf)
      (output_elementaryCore output leaf) n B block Y earlier inY
  exact (image x).mp (Finset.mem_union_right _ remaining)

end PrefixAtoms

/-! ## The transfers at the nodes -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A link split read by a link is a transfer to the link's factor**: the
majorant of two prefix ports whose target ports read `l` is the factor of `l`
after the Gaussian test. -/
theorem weighted_transfer_to_linkFactorB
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
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (l : source.molecule.data.incidence.Link)
    (P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
    (reads : LinkReadsB output leaf l
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁))
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₂)))
    (c : ℝ≥0∞)
    (transfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * edgeLinkMajorantB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
            P₂)) original)
      n more c) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * linkFactorB output leaf l original) n more c := by
  refine weighted_transfer_congrB p hd two f0 finite (fun _ => rfl) ?_ transfer
  intro original
  exact speed_gaussian_mul_congr_of_regularB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest
    (fun state => H state * edgeLinkMajorantB d p.epsilon
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P₁))
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P₂))
      state)
    (fun state => H state * linkFactorB output leaf l state)
    (fun state regular => by
      rw [prefix_ports_majorant_eq_linkFactorB output leaf select noTwo n l P₁ P₂ reads state
        regular])
    original

/-- **The transfer at a `{3}` link node**: the link split with the
position-pair event of an end pair (derived) or the external position event
(given the chart premise), and the literal default; the weight gains the
factor of the link read by the witness; the cost is `goodThreeOtherCostB`. -/
theorem three_link_node_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (nodeMass : ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq q ell before highest alpha Cv M)
    (externalSlots : ThreeExternalSlotsB p output leaf select noTwo)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : ThreeLinkNodeB output leaf B)
    (l : source.molecule.data.incidence.Link) (reads : LinkWitnessReadsB output leaf B l) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * linkFactorB output leaf l original) n more
      (goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma) := by
  unfold goodThreeOtherCostB
  obtain ⟨three, unselected, notPair, -, -, -, -, -⟩ := node
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨e, e', witness, readsEdges⟩ := reads
  have siteOf : ∀ (X : (output.word.target leaf.1).incidence.CutComponent)
      (a : (output.word.target leaf.1).incidence.Atom),
      (outputMolecule output.word leaf)[B.source]? = some X → X.atoms = {a} → R.atom site = a := by
    intro X a lookup atomsX
    have inX := block_componentB output leaf select n B block X lookup
    obtain ⟨-, shape⟩ := refineComponentB_three inX three
    have blockAtoms : B.atoms = X.atoms := by
      rcases shape with ⟨-, atoms⟩ | ⟨pairA, -⟩
      · exact atoms
      · exact absurd ⟨X, lookup, pairA⟩ notPair
    exact Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  rcases witness with endPair | ⟨-, external⟩ | ⟨isolated, -⟩
  · obtain ⟨X, lookup, a, atomsX, endPairAt⟩ := endPair
    have siteEq := siteOf X a lookup atomsX
    obtain ⟨ati, atj, different, -, -, nonserial⟩ := endPairAt
    obtain ⟨P₁, hP₁, at₁⟩ := prefix_port_of_target output leaf select noTwo n bound site e
      (by rw [ati, siteEq])
    obtain ⟨P₂, hP₂, at₂⟩ := prefix_port_of_target output leaf select noTwo n bound site e'
      (by rw [atj, siteEq])
    have distinct : P₁ ≠ P₂ := fun same => different (by rw [← hP₁, ← hP₂, same])
    have nonserialR : R.data.incidence.atomKind site = .O →
        ¬ R.data.incidence.SerialPortsAt P₁ P₂ := by
      intro kindO serial
      obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
      have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
        rw [← siteEq, ← R.atomKind]
        exact kindO
      have targetSerial := (faithful P₁ P₂).mp serial
      rw [hP₁, hP₂] at targetSerial
      exact nonserial targetKind targetSerial
    have near := weighted_end_pair_near_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg small H
          measurableH weightOne n more site kept P₁ P₂ at₁ at₂ distinct nonserialR
    have split := link_split_kept_three_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass H measurableH
          weightOne n more B block three unselected _ _ _ near
    exact weighted_transfer_to_linkFactorB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H n more l P₁ P₂
        (by rw [hP₁, hP₂]; exact readsEdges) _ split
  · have copy := external
    obtain ⟨X, lookup, a, atomsX, e1, -, -, ⟨n', live⟩, -, atE, -⟩ := copy
    have siteEq := siteOf X a lookup atomsX
    obtain ⟨P₁, hP₁, at₁⟩ := prefix_port_of_target output leaf select noTwo n bound site e
      (by rw [atE, siteEq])
    obtain ⟨Y, earlierY, n'In, atN', -⟩ := live
    obtain ⟨earlier, earlierEq⟩ := earlier_atom_free_after_nodeB output leaf select noTwo n more B
      block site (by rw [atomsEq]; exact Finset.mem_singleton_self _) Y earlierY n' n'In
    let b := ActualProfileCutTree.P818.outputAtomEmbedding R.data R.wf (Finset.univ.erase site)
      true earlier
    have bAtom : R.atom b = n' := earlierEq
    have bNe : b ≠ site := (Finset.mem_erase.mp (FreeRemainder.outputAtom_mem R _ earlier)).1
    obtain ⟨P₂, hP₂, at₂⟩ := prefix_port_of_target output leaf select noTwo n bound b e'
      (by rw [atN', bAtom])
    obtain ⟨q₂, hq₂⟩ := exists_decodePort_free_of_ne_site R.data R.wf site P₂
      (by rw [at₂]; exact bNe)
    obtain ⟨notFixedC, notFixedO⟩ := externalSlots n more B block three unselected e e' external
      site kept P₁ hP₁ at₁
    have near := weighted_external_near_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg small H
          measurableH weightOne n more site kept P₁ at₁ q₂ notFixedC notFixedO
    rw [hq₂] at near
    have split := link_split_kept_three_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass H measurableH
          weightOne n more B block three unselected _ _ _ near
    exact weighted_transfer_to_linkFactorB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H n more l P₁ P₂
        (by rw [hP₁, hP₂]; exact readsEdges) _ split
  · exact absurd (three.symm.trans isolated) (by decide)

/-- **The transfer at a `{4}` link node**: the link split with the near
transfer of the witness (`FourLinkNearTransfersB`) and the bad `{4}` box
default; the weight gains the factor of the link read by the witness; the
cost is `goodFourCostB + ε^υ · badFourCostB`. -/
theorem four_link_node_transferB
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
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (fourNear : FourLinkNearTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : FourLinkNodeB output leaf B)
    (l : source.molecule.data.incidence.Link) (reads : LinkWitnessReadsB output leaf B l) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * linkFactorB output leaf l original) n more
      (goodFourCostB d p.epsilon Cx Cv +
        ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * badFourCostB d p.epsilon Cx Cv) := by
  obtain ⟨isolated, four, -, -, -⟩ := node
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨e, e', witness, readsEdges⟩ := reads
  have ports : BlockEndPairPortsB output leaf B e e' ∨ BlockFourExternalPortsB output leaf B e e' := by
    rcases witness with endPair | ⟨three, -⟩ | ⟨-, external⟩
    · exact Or.inl endPair
    · exact absurd (three.symm.trans isolated) (by decide)
    · exact Or.inr external
  have atomOf : ∀ (X : (output.word.target leaf.1).incidence.CutComponent)
      (a : (output.word.target leaf.1).incidence.Atom),
      (outputMolecule output.word leaf)[B.source]? = some X → X.atoms = {a} → a ∈ B.atoms := by
    intro X a lookup atomsX
    have inX := block_componentB output leaf select n B block X lookup
    obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
    rw [blockAtoms, atomsX]
    exact Finset.mem_singleton_self a
  have portsOf : ∃ P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁ = e ∧
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₂ = e' := by
    rcases ports with endPair | external
    · obtain ⟨X, lookup, a, atomsX, ati, atj, -⟩ := endPair
      obtain ⟨site, siteEq⟩ := prefix_atom_of_blockB output leaf select noTwo n more B block
        (atomOf X a lookup atomsX)
      obtain ⟨P₁, hP₁, -⟩ := prefix_port_of_target output leaf select noTwo n bound site e
        (by rw [ati, siteEq])
      obtain ⟨P₂, hP₂, -⟩ := prefix_port_of_target output leaf select noTwo n bound site e'
        (by rw [atj, siteEq])
      exact ⟨P₁, P₂, hP₁, hP₂⟩
    · obtain ⟨X, lookup, a, atomsX, ⟨n', Y, earlierY, n'In, atN', -⟩, -, atE⟩ := external
      obtain ⟨site, siteEq⟩ := prefix_atom_of_blockB output leaf select noTwo n more B block
        (atomOf X a lookup atomsX)
      obtain ⟨b, bAtom⟩ := prefix_atom_of_earlierB output leaf select noTwo n more B block Y
        earlierY n'In
      obtain ⟨P₁, hP₁, -⟩ := prefix_port_of_target output leaf select noTwo n bound site e
        (by rw [atE, siteEq])
      obtain ⟨P₂, hP₂, -⟩ := prefix_port_of_target output leaf select noTwo n bound b e'
        (by rw [atN', bAtom])
      exact ⟨P₁, P₂, hP₁, hP₂⟩
  obtain ⟨P₁, P₂, hP₁, hP₂⟩ := portsOf
  have near := fourNear alpha choices orientations schedule theta n more B block isolated four e e'
    ports P₁ P₂ hP₁ hP₂ H measurableH weightOne
  have split := link_split_isolated_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne n more B
        block isolated four smallFour Cx radiusBound _ _ _ near
  exact weighted_transfer_to_linkFactorB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq gamma q ell before highest alpha Cv H n more l P₁ P₂
      (by rw [hP₁, hP₂]; exact readsEdges) _ split

/-- **The transfer at a node that is not a link node, uniformly in the
weight**: the case analysis of the unweighted dispatch (`eventCostB_transferB`)
with the uniform transfers (literal, `TimesNear`, good end pair, bad `{4}` box)
and the named uniform transfers; the extra cost of a good unmarked `{4}`
without a link is spent by monotonicity. -/
theorem nonlink_uniform_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (Cv M Cx : ℝ) (CvNonneg : 0 ≤ Cv) (smallQuarter : p.epsilon ≤ 1 / 4)
    (nodeMass : ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq q ell before highest alpha Cv M)
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (thirtyThreeA : ThirtyThreeAUniformTransfersB p hd two f0 finite output leaf select noTwo beta
      Bq gamma q ell before highest Cv)
    (goodThreeOther : GoodThreeOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq gamma q ell before highest Cv)
    (goodFourOther : GoodFourOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq gamma q ell before highest Cv Cx)
    (fortyFour : FortyFourUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      gamma q ell before highest Cv Cx)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (notLink : ¬ LinkNodeB output leaf B) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (linkEventCostB p output leaf select noTwo gamma Cv M Cx n) := by
  rw [linkEventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block]
  have literal := uniform_literal_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass n more
  have localization := collisionLocalizationMass_ne_top (d := d) gammaPositive
  unfold blockEventCostB blockLinkExtraCostB
  by_cases three : B.tag = .three ∧ B.select = false
  · have notIsolated : ¬ (B.tag = .isolated ∧ BlockFourB output leaf B ∧ BlockGoodB output leaf B ∧
        ¬ BlockGainMarkedB output leaf B) := fun h => absurd (three.1.symm.trans h.1) (by decide)
    rw [ite_eq_left three, ite_eq_right notIsolated, add_zero]
    by_cases pair : BlockThirtyThreeAB output leaf B
    · rw [ite_eq_left pair]
      by_cases good : BlockGoodB output leaf B
      · rw [ite_eq_left good]
        exact thirtyThreeA alpha choices orientations schedule theta n more B block three.1 three.2
          pair good
      · rw [ite_eq_right good]
        exact literal
    · rw [ite_eq_right pair]
      by_cases good : BlockGoodB output leaf B
      · rw [ite_eq_left good]
        by_cases near : BlockTimesNearB output leaf B
        · rw [ite_eq_left near]
          exact uniform_timesNear_block_transferB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more B block
                three.1 three.2 pair near
        · rw [ite_eq_right near]
          by_cases gain : BlockGainMarkedB output leaf B
          · rw [ite_eq_left gain]
            exact literal
          · rw [ite_eq_right gain]
            by_cases pairNear : BlockPairNearB output leaf B
            · exact uniform_transfer_monoB p hd two f0 finite
                (uniform_goodThree_pair_transferB p hd two f0 finite output leaf select noTwo
                  choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive
                    q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv CvNonneg
                      smallQuarter n more B block three.1 three.2 pairNear)
                le_self_add (ENNReal.add_ne_top.mpr ⟨goodThreeRateB_ne_top _ _ _ _,
                  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
                    ENNReal.ofReal_ne_top localization)⟩)
            · have noEndPair : ¬ BlockEndPairLinkB output leaf B := fun link =>
                notLink (Or.inl ⟨three.1, three.2, pair, good, near, gain, pairNear, Or.inl link⟩)
              have noExternal : ¬ BlockThreeExternalLinkB output leaf B := fun link =>
                notLink (Or.inl ⟨three.1, three.2, pair, good, near, gain, pairNear, Or.inr link⟩)
              exact goodThreeOther alpha choices orientations schedule theta n more B block three.1
                three.2 pair good near gain pairNear noEndPair noExternal
      · rw [ite_eq_right good]
        exact literal
  · rw [ite_eq_right three]
    by_cases isolated : B.tag = .isolated
    · rw [ite_eq_left isolated]
      by_cases four : BlockFourB output leaf B
      · rw [ite_eq_left four]
        by_cases goodFree : BlockGoodB output leaf B ∧ ¬ BlockGainMarkedB output leaf B
        · rw [ite_eq_left goodFree, ite_eq_left ⟨isolated, four, goodFree.1, goodFree.2⟩]
          have noEndPair : ¬ BlockEndPairLinkB output leaf B := fun link =>
            notLink (Or.inr ⟨isolated, four, goodFree.1, goodFree.2, Or.inl link⟩)
          have noExternal : ¬ BlockFourExternalLinkB output leaf B := fun link =>
            notLink (Or.inr ⟨isolated, four, goodFree.1, goodFree.2, Or.inr link⟩)
          exact uniform_transfer_monoB p hd two f0 finite
            (goodFourOther alpha choices orientations schedule theta n more B block isolated four
              goodFree.1 goodFree.2 noEndPair noExternal)
            le_self_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
        · rw [ite_eq_right goodFree, ite_eq_right (fun h => goodFree ⟨h.2.2.1, h.2.2.2⟩), add_zero]
          exact uniform_badFour_block_transferB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta tau_same beta betaPositive gamma gammaPositive.le q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more B block
                isolated four smallFour Cx radiusBound
      · rw [ite_eq_right four, ite_eq_right (fun h => four h.2.1), add_zero]
        exact fortyFour alpha choices orientations schedule theta n more B block isolated four
    · rw [ite_eq_right isolated, ite_eq_right (fun h => isolated h.1), add_zero]
      exact literal

end Transfers

/-! ## The link-weighted dispatch -/

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted node transfers of the link-weighted dispatch.** For a valid
link assignment `a`, at every lattice label, choice, orientation, schedule and
angle and at every nonterminal index `n`, the node transfers from the weight
`a.weight n` to `a.weight (n + 1)` with the cost `linkEventCostB … n`: at a
link node, the link split consumes the factor of the assigned link (its
`ε^υ` is in the cost); at every other node the weight is unchanged. -/
theorem linkEventCostB_weighted_transferB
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
    (thirtyThreeA : ThirtyThreeAUniformTransfersB p hd two f0 finite output leaf select noTwo beta
      Bq gamma q ell before highest Cv)
    (goodThreeOther : GoodThreeOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq gamma q ell before highest Cv)
    (goodFourOther : GoodFourOtherUniformTransfersB p hd two f0 finite output leaf select noTwo
      beta Bq gamma q ell before highest Cv Cx)
    (fortyFour : FortyFourUniformTransfersB p hd two f0 finite output leaf select noTwo beta Bq
      gamma q ell before highest Cv Cx)
    (externalSlots : ThreeExternalSlotsB p output leaf select noTwo)
    (fourNear : FourLinkNearTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx)
    (a : LinkAssignmentB output leaf select) (valid : LinkAssignmentValidB output leaf select a) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n) (a.weight (n + 1))
        n more (linkEventCostB p output leaf select noTwo gamma Cv M Cx n) := by
  intro alpha choices orientations schedule theta n more
  have measurableH := a.measurable_weight n
  have weightOne := a.weight_le_one p.epsilon_positive p.epsilon_lt_one.le n
  have below : n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  obtain ⟨B, block⟩ : ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? =
      some B := ⟨_, List.getElem?_eq_getElem below⟩
  by_cases link : LinkNodeB output leaf B
  · obtain ⟨l, lmem, lnode⟩ := valid.covers n (by omega) B block link
    obtain ⟨B', block', -, reads⟩ := valid.atLinkNodes l lmem
    rw [lnode, block] at block'
    have same : B = B' := Option.some.inj block'
    subst same
    rw [a.weight_succ_of_link n l lmem lnode,
      linkEventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block]
    rcases link with three | four
    · have cost : blockEventCostB p output leaf select noTwo gamma Cv M Cx n B +
          blockLinkExtraCostB p output leaf Cx Cv B =
          goodThreeOtherCostB d Cv p.epsilon (input.tau.1 : ℝ) gamma := by
        obtain ⟨tag, selected, pair, good, near, gain, -, -⟩ := three
        unfold blockEventCostB blockLinkExtraCostB
        rw [ite_eq_left ⟨tag, selected⟩, ite_eq_right pair, ite_eq_left good, ite_eq_right near, ite_eq_right gain,
          ite_eq_right (fun h => absurd (tag.symm.trans h.1) (by decide)), add_zero]
      rw [cost]
      exact three_link_node_transferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
          highest T horizon Bq BqNonnegative solutionBound alpha Cv M CvNonneg smallQuarter
            (nodeMass alpha choices orientations schedule theta) externalSlots (a.weight n)
              measurableH weightOne n more B block three l reads
    · have cost : blockEventCostB p output leaf select noTwo gamma Cv M Cx n B +
          blockLinkExtraCostB p output leaf Cx Cv B =
          goodFourCostB d p.epsilon Cx Cv +
            ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
              badFourCostB d p.epsilon Cx Cv := by
        obtain ⟨tag, fourB, good, gain, -⟩ := four
        unfold blockEventCostB blockLinkExtraCostB
        rw [ite_eq_right (fun h => absurd (tag.symm.trans h.1) (by decide)), ite_eq_left tag, ite_eq_left fourB,
          ite_eq_left ⟨good, gain⟩, ite_eq_left ⟨tag, fourB, good, gain⟩]
      rw [cost]
      exact four_link_node_transferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta tau_same beta betaPositive gamma gammaPositive.le q ell before
          highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx smallFour radiusBound
            fourNear (a.weight n) measurableH weightOne n more B block four l reads
  · have none : ∀ l ∈ a.nodeLinks, a.node l ≠ n := by
      intro l lmem same
      obtain ⟨B', block', node', -⟩ := valid.atLinkNodes l lmem
      rw [same, block] at block'
      have sameB : B = B' := Option.some.inj block'
      subst sameB
      exact link node'
    rw [a.weight_succ_of_none n none]
    exact nonlink_uniform_transferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest T horizon
        Bq BqNonnegative solutionBound alpha Cv M Cx CvNonneg smallQuarter
          (nodeMass alpha choices orientations schedule theta) smallFour radiusBound thirtyThreeA
            goodThreeOther goodFourOther fortyFour n more B block link (a.weight n) measurableH
              weightOne

end Dispatch

/-! ## The per-node bounds of the per-leaf rate -/

section Bounds

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A unit node costs at most `1`**: a unit block is not isolated, so it
carries no extra cost. -/
theorem linkEventCostB_unitB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv M Cx : ℝ) :
    ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf select n →
        linkEventCostB p output leaf select noTwo gamma Cv M Cx n ≤ 1 := by
  intro n below unit
  have base := eventCostB_unitB p output leaf select noTwo gamma Cv M Cx n below unit
  have reverseBelow :
      n < (refinePlanB select (outputMolecule output.word leaf)).reverse.length := by
    rw [List.length_reverse]
    omega
  obtain ⟨B, block⟩ : ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? =
      some B := ⟨_, List.getElem?_eq_getElem reverseBelow⟩
  have isUnit : BlockUnitB B := by
    by_contra notUnit
    exact unit ⟨B, block, notUnit⟩
  have extra : blockLinkExtraCostB p output leaf Cx Cv B = 0 := by
    unfold blockLinkExtraCostB
    rw [ite_eq_right]
    rintro ⟨isolated, -⟩
    rcases isUnit with two | ⟨three, -⟩
    · exact absurd (two.symm.trans isolated) (by decide)
    · exact absurd (three.symm.trans isolated) (by decide)
  rw [linkEventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block, extra, add_zero,
    ← eventCostB_of_block p output leaf select noTwo gamma Cv M Cx n B block]
  exact base

/-- **A loss node, weighted by the gain weight of its block, costs at most
`2 c₁ |log ε|^K₁` times the (9.78) factor of its block** (`c₁`, `K₁` of
`eventCostB_lossB`): the event cost is bounded by `eventCostB_lossB`, and the
extra cost `ε^υ · ε^(-(d-1)) |log ε|^K` of a good unmarked `{4}` is at most
`c₁ |log ε|^K₁` times its factor `ε^υ · ε^(-(d-1))`. -/
theorem linkEventCostB_lossB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma0 : ℝ) (gamma0Positive : 0 < gamma0) (Cv Cx : ℝ)
    (logOne : 1 ≤ |Real.log p.epsilon|) :
    ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf select n →
        ENNReal.ofReal (prefixGainWeightB output leaf select n) *
            linkEventCostB p output leaf select noTwo (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv)))
              Cv (p.epsilon ^ RawIncidence.upsilon d *
                |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) Cx n ≤
          ENNReal.ofReal (2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
              |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) *
            ENNReal.ofReal (prefixBlockFactorB output leaf select n) := by
  intro n below loss
  have base := eventCostB_lossB p output leaf select noTwo gamma0 gamma0Positive Cv Cx logOne n
    below loss
  obtain ⟨B, block, -⟩ := loss
  have positive := p.epsilon_positive
  have tauNonneg : 0 ≤ (input.tau.1 : ℝ) := NNReal.coe_nonneg _
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have c₁One : 1 ≤ eventLossConstantB d gamma0 (input.tau.1 : ℝ) :=
    one_le_eventLossConstantB d gamma0Positive tauNonneg
  have LK₁ : 0 ≤ |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx :=
    Real.rpow_nonneg LPositive.le _
  have extraBound : ENNReal.ofReal (prefixGainWeightB output leaf select n) *
      blockLinkExtraCostB p output leaf Cx Cv B ≤
      ENNReal.ofReal (eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
          |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) *
        ENNReal.ofReal (prefixBlockFactorB output leaf select n) := by
    unfold blockLinkExtraCostB
    split_ifs with h
    · obtain ⟨isolated, ⟨X, lookup, fourX⟩, good, -⟩ := h
      have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take B.source)
          X := by
        obtain ⟨X', lookup', g⟩ := good
        rw [Option.some.inj (lookup'.symm.trans lookup)] at g
        exact g
      have factor : prefixBlockFactorB output leaf select n =
          p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) := by
        rw [prefixBlockFactorB_of_block output leaf select n B block,
          isolated_block_factorB_of_four output leaf lookup fourX isolated, ite_eq_left goodX]
      have wOne : ENNReal.ofReal (prefixGainWeightB output leaf select n) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (prefixGainWeightB_le_one output leaf select positive
          p.epsilon_lt_one.le n)
      have far := Real.rpow_nonneg positive.le (RawIncidence.upsilon d)
      have bad := Real.rpow_nonneg positive.le (-((d : ℝ) - 1))
      have k_four : fourLogExponent d Cx Cv ≤ eventLossExponentB d Cv Cx :=
        le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
      have powerLe : |Real.log p.epsilon| ^ fourLogExponent d Cx Cv ≤
          eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
            |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx :=
        (Real.rpow_le_rpow_of_exponent_le logOne k_four).trans
          (le_mul_of_one_le_left LK₁ c₁One)
      have scalar : p.epsilon ^ RawIncidence.upsilon d *
          (p.epsilon ^ (-((d : ℝ) - 1)) * |Real.log p.epsilon| ^ fourLogExponent d Cx Cv) ≤
          eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
              |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx *
            (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1))) := by
        have product := mul_le_mul_of_nonneg_left powerLe (mul_nonneg far bad)
        calc
          _ = (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1))) *
                |Real.log p.epsilon| ^ fourLogExponent d Cx Cv := by ring
          _ ≤ _ := product
          _ = _ := by ring
      have extraEq : ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
          badFourCostB d p.epsilon Cx Cv =
          ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
            (p.epsilon ^ (-((d : ℝ) - 1)) * |Real.log p.epsilon| ^ fourLogExponent d Cx Cv)) := by
        unfold badFourCostB
        rw [Section92ActualIsolatedGoodEventMass.farThreshold_eq, ← ENNReal.ofReal_mul far]
      rw [extraEq, factor, ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans c₁One) LK₁)]
      exact (mul_le_mul' wOne le_rfl).trans ((one_mul _).le.trans (ENNReal.ofReal_le_ofReal scalar))
    · rw [mul_zero]
      exact bot_le
  rw [linkEventCostB_of_block p output leaf select noTwo
    (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) Cv
    (p.epsilon ^ RawIncidence.upsilon d * |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv)
    Cx n B block, mul_add]
  rw [eventCostB_of_block p output leaf select noTwo
    (gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))) Cv
    (p.epsilon ^ RawIncidence.upsilon d * |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv)
    Cx n B block] at base
  have doubled : ENNReal.ofReal (2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
      |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) =
      2 * ENNReal.ofReal (eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
        |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal (eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
            |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) *
          ENNReal.ofReal (prefixBlockFactorB output leaf select n) +
        ENNReal.ofReal (eventLossConstantB d gamma0 (input.tau.1 : ℝ) *
            |Real.log p.epsilon| ^ eventLossExponentB d Cv Cx) *
          ENNReal.ofReal (prefixBlockFactorB output leaf select n) := add_le_add base extraBound
    _ = _ := by
      rw [doubled]
      ring

/-- **The link-weighted dispatch at the fold parameter, with everything the
weighted per-leaf rate consumes** (the weighted form of
`eventCostB_fold_dispatchB`): at `γ = γ₀ |log ε|^(-2 Cv)` and the `{33B}` node
mass `M = ε^υ |log ε|^K` (Proposition 9.3(2), produced from the (9.23)
export), for a valid link assignment `a`, the ONE cost function
`linkEventCostB …` (it reads no label, choice, orientation, schedule or angle)
is finite, transfers from `a.weight n` to `a.weight (n + 1)` at every node,
label, choice, orientation, schedule and angle, costs at most `1` at every unit
node and, weighted by the gain weight of its block, at most
`c₁ |log ε|^K₁` times the (9.78) factor of its block at every loss node, for
every `c₁ ≥ 2 · eventLossConstantB` and `K₁ ≥ eventLossExponentB`. The named
uniform transfers and the slot premises of the links are the only open
inputs. -/
theorem linkEventCostB_fold_dispatchB {hd : 2 ≤ d}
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
    (logOne : 1 ≤ |Real.log p.epsilon|) (smallQuarter : p.epsilon ≤ 1 / 4)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (smallLeaf : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau)
    (smallNonserial : p.epsilon ≤ MixedFixedRootComposition.ThirtyThreeB.nonserialThreshold d)
    (smallFour : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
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
    (a : LinkAssignmentB output leaf select) (valid : LinkAssignmentValidB output leaf select a) :
    let gamma := gamma0 * |Real.log p.epsilon| ^ (-(2 * Cv))
    let M := p.epsilon ^ RawIncidence.upsilon d *
      |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv
    let cost := linkEventCostB p output leaf select noTwo gamma Cv M Cx
    (∀ j, cost j ≠ ⊤) ∧
    (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n) (a.weight (n + 1))
        n more (cost n)) ∧
    (∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf select n → cost n ≤ 1) ∧
    ∀ c₁ K₁ : ℝ, 2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) ≤ c₁ →
      eventLossExponentB d Cv Cx ≤ K₁ →
      ∀ n < (refinePlanB select (outputMolecule output.word leaf)).length - 1,
        PrefixNodeNonUnitB output leaf select n →
          ENNReal.ofReal (prefixGainWeightB output leaf select n) * cost n ≤
            ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
              ENNReal.ofReal (prefixBlockFactorB output leaf select n) := by
  intro gamma M cost
  have LPositive : 0 < |Real.log p.epsilon| := zero_lt_one.trans_le logOne
  have gammaPositive : 0 < gamma := mul_pos gamma0Positive (Real.rpow_pos_of_pos LPositive _)
  refine ⟨linkEventCostB_ne_top p output leaf select noTwo gamma gammaPositive Cv M Cx, ?_,
    linkEventCostB_unitB p output leaf select noTwo gamma Cv M Cx, ?_⟩
  · exact linkEventCostB_weighted_transferB p hd two f0 finite output leaf select noTwo tau_same
      beta betaPositive gamma gammaPositive q ell before highest T horizon Bq BqNonnegative
      solutionBound Cv M Cx CvNonneg smallQuarter
      (fun alpha choices orientations schedule theta =>
        thirtyThreeBNodeMass_of_restriction p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
          BqNonnegative solutionBound alpha Cv separated smallLeaf smallNonserial)
      smallFour radiusBound thirtyThreeA goodThreeOther goodFourOther fortyFour externalSlots
      fourNear a valid
  · intro c₁ K₁ c₁Le K₁Le n below loss
    have bound := linkEventCostB_lossB p output leaf select noTwo gamma0 gamma0Positive Cv Cx
      logOne n below loss
    have tauNonneg : 0 ≤ (input.tau.1 : ℝ) := NNReal.coe_nonneg _
    have constantNonneg : 0 ≤ 2 * eventLossConstantB d gamma0 (input.tau.1 : ℝ) := by
      have := one_le_eventLossConstantB d gamma0Positive tauNonneg
      linarith
    refine bound.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul c₁Le (Real.rpow_le_rpow_of_exponent_le logOne K₁Le)
      (Real.rpow_nonneg LPositive.le _) (constantNonneg.trans c₁Le)

end Bounds





end

end Boltzmann.Estimates.Section92ActualLinkDispatchB
