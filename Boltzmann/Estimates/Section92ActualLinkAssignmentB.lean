module

public import Boltzmann.Estimates.Section92ActualLinkWeightedPaymentB
public import Boltzmann.Estimates.Section92ActualGoodThreeTransfersB
public import Boltzmann.Estimates.Prop1218ActualPrefixLinkReader

/-!
# The initial links of a word leaf: goodness links, source links and their weights

Locked arXiv:2408.07818v3: the initial-link factor (3.9) (printed p. 33),
Definition 8.12 (the variables of the edges of a cut molecule, pp. 71–72),
Definition 9.4(3a), (3e), (3f) (pp. 83–84), Proposition 9.2(3)–(4) (p. 77)
and the remark before (9.78) (p. 89).

Definition 9.4 reads an initial link on the leaf target: two target edges
`E₁`, `E₂` are linked (`LinksEdges`) when they lie in the maximal ov-segments of
the two bottom ends of a target link. The weighted fold
(`Section92ActualLinkWeightedFoldB`) and the weighted payment
(`Section92ActualLinkWeightedPaymentB`) carry SOURCE links, read at the target
images of their bottom ends (`sourceLinkWeightB_restored_eq_targetB`). This module
translates between the two and assembles the per-leaf weights of an assignment
of source links to the nodes of the actual extended prefix.

* `linkFirstB`, `linkSecondB`: the two bottom ends of a source link;
  `linkFactorB l`: its majorant at the target images of its two ends.
* `exists_linkReadsB_of_linksEdges`: a goodness link of the leaf target is read
  by a SOURCE link: the deletion trace carries every source link to a target
  link with the image bottom ends (`q1218_actual_prefix_linkEnds`), so the two
  target edges lie in the maximal ov-segments of the images of the two source
  ends (`LinkReadsB`).
* `linkFactorB_eq_of_reads`: phases agree along a maximal ov-segment on a
  regular target state, so the majorant of two edges read by `l` is the
  majorant `linkFactorB l`; `prefix_port_original_phaseB`: on a regular target
  state, the original edge of a prefix port carries the phase of the target
  port; `prefix_ports_majorant_eq_linkFactorB`: the majorant of two prefix ports
  whose target ports are read by `l` is `linkFactorB l` on regular states, hence
  on the support of the fold's Gaussian test
  (`regular_of_speed_gaussian_ne_zeroB`).
* `LinkAssignmentB`: per leaf, a finite set of source links consumed at nodes
  (at most one per node, every node before the terminal index) and a disjoint
  finite set of links consumed at the terminal; `LinkAssignmentB.weight n` is
  the product of the factors of the links consumed before `n`
  (`assignedLinkWeightB`), `terminalFactor` the product of the terminal links;
  `weight_terminal_mul`: at the terminal index the two make the product over
  all links; `sourceLinkWeightB_restored_eq_assignmentB`: on the support of the
  fold's Gaussian test this is the source link weight at the restored state.

## Nonclaims

No node transfer, no event mass and no choice of links from the
classification is made here (`Section92ActualLinkDispatchB`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkAssignmentB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB AnglesB OrientationsB)
open ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB2
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedPaymentB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The two ends of a source link -/

section Ends

/-- The first bottom end of a link (a representative of its unordered pair). -/
def linkFirstB (data : MoleculeData) (link : data.incidence.Link) : data.incidence.BottomEnd :=
  (Quot.out (data.links.linkEnds link)).1

/-- The second bottom end of a link. -/
def linkSecondB (data : MoleculeData) (link : data.incidence.Link) : data.incidence.BottomEnd :=
  (Quot.out (data.links.linkEnds link)).2

theorem linkEnds_eq_firstB_secondB (data : MoleculeData) (link : data.incidence.Link) :
    data.links.linkEnds link = Sym2.mk (linkFirstB data link) (linkSecondB data link) :=
  (Quot.out_eq _).symm

end Ends

/-! ## The factor of a source link and the goodness links -/

section Factor

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The factor of a source link on the leaf target**: the link majorant of
the target images of its two bottom ends. -/
def linkFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (link : source.molecule.data.incidence.Link)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) : ℝ≥0∞ :=
  edgeLinkMajorantB d epsilon
    ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data link).1)
    ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data link).1) state

theorem measurable_linkFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (link : source.molecule.data.incidence.Link) :
    Measurable (linkFactorB output leaf link) :=
  measurable_edgeLinkMajorantB epsilon _ _

theorem linkFactorB_le_one (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (link : source.molecule.data.incidence.Link)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    linkFactorB output leaf link state ≤ 1 :=
  edgeLinkMajorantB_le_one positive small _ _ state

theorem linkFactorB_ne_top (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (link : source.molecule.data.incidence.Link)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    linkFactorB output leaf link state ≠ ⊤ :=
  edgeLinkMajorantB_ne_top epsilon _ _ state

/-- **Two target edges read a source link**: each lies in the maximal
ov-segment (of the leaf target) of the image of one of the link's two bottom
ends, in one of the two orders. -/
def LinkReadsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (link : source.molecule.data.incidence.Link)
    (E₁ E₂ : (output.word.target leaf.1).incidence.Edge) : Prop :=
  ((output.word.target leaf.1).incidence.SameMaximalOvSegment E₁
      ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data link).1) ∧
    (output.word.target leaf.1).incidence.SameMaximalOvSegment E₂
      ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data link).1)) ∨
  ((output.word.target leaf.1).incidence.SameMaximalOvSegment E₁
      ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data link).1) ∧
    (output.word.target leaf.1).incidence.SameMaximalOvSegment E₂
      ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data link).1))

/-- **A goodness link of the leaf target is read by a source link.** The
target link of Definition 9.4 is the image of a source link under the
deletion trace, whose bottom ends are the images of the source ends
(`q1218_actual_prefix_linkEnds`, `q1218_actual_prefix_bottomEndEdge`). -/
theorem exists_linkReadsB_of_linksEdges (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {E₁ E₂ : (output.word.target leaf.1).incidence.Edge}
    (linked : RawIncidence.LinksEdges (goodnessContext input output.word leaf).links E₁ E₂) :
    ∃ link : source.molecule.data.incidence.Link, LinkReadsB output leaf link E₁ E₂ := by
  obtain ⟨b, b', targetLink, hb, hb', ends, same₁, same₂⟩ := linked
  let trace := output.word.trace leaf.1
  let sourceLink := (q1218_actual_prefix_linkEquiv trace).symm targetLink
  refine ⟨sourceLink, ?_⟩
  have image : (output.word.target leaf.1).links.linkEnds targetLink =
      Sym2.mk (q1218_actual_prefix_bottomEndEquiv trace (linkFirstB source.molecule.data sourceLink))
        (q1218_actual_prefix_bottomEndEquiv trace
          (linkSecondB source.molecule.data sourceLink)) := by
    have mapped := q1218_actual_prefix_linkEnds trace sourceLink
    rw [Equiv.apply_symm_apply, linkEnds_eq_firstB_secondB source.molecule.data sourceLink,
      Sym2.map_mk] at mapped
    exact mapped
  change (output.word.target leaf.1).links.linkEnds targetLink = Sym2.mk ⟨b, hb⟩ ⟨b', hb'⟩ at ends
  rw [ends] at image
  have firstEdge := q1218_actual_prefix_bottomEndEdge trace (linkFirstB source.molecule.data sourceLink)
  have secondEdge := q1218_actual_prefix_bottomEndEdge trace
    (linkSecondB source.molecule.data sourceLink)
  rcases Sym2.eq_iff.mp image with ⟨first, second⟩ | ⟨first, second⟩
  · left
    have hbEq : b = trace.edgeMap (linkFirstB source.molecule.data sourceLink).1 :=
      (congrArg Subtype.val first).trans firstEdge
    have hb'Eq : b' = trace.edgeMap (linkSecondB source.molecule.data sourceLink).1 :=
      (congrArg Subtype.val second).trans secondEdge
    exact ⟨hbEq ▸ same₁, hb'Eq ▸ same₂⟩
  · right
    have hbEq : b = trace.edgeMap (linkSecondB source.molecule.data sourceLink).1 :=
      (congrArg Subtype.val first).trans secondEdge
    have hb'Eq : b' = trace.edgeMap (linkFirstB source.molecule.data sourceLink).1 :=
      (congrArg Subtype.val second).trans firstEdge
    exact ⟨hbEq ▸ same₁, hb'Eq ▸ same₂⟩

/-- A target state at which every target atom is in regular contact. -/
def TargetRegularB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) : Prop :=
  ∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
    atom).definition73RegularContactStateSet epsilon

/-- **Phases agree along a maximal ov-segment**, so the majorant of two edges
read by a link is the link's factor at every regular target state. -/
theorem linkFactorB_eq_of_reads (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (link : source.molecule.data.incidence.Link)
    {E₁ E₂ : (output.word.target leaf.1).incidence.Edge}
    (reads : LinkReadsB output leaf link E₁ E₂)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : TargetRegularB output leaf state) :
    edgeLinkMajorantB d epsilon E₁ E₂ state = linkFactorB output leaf link state := by
  have path := (output.word.trace leaf.1).target_wellFormed.linePathWellFormed
  have phase : ∀ {e f : (output.word.target leaf.1).incidence.Edge},
      (output.word.target leaf.1).incidence.SameMaximalOvSegment e f →
        state.1 e = state.1 f := fun same =>
    path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed) epsilon state regular same
  unfold linkFactorB edgeLinkMajorantB
  rcases reads with ⟨same₁, same₂⟩ | ⟨same₁, same₂⟩
  · rw [phase same₁, phase same₂]
  · rw [phase same₁, phase same₂, dist_comm]

end Factor

/-! ## Prefix ports on regular target states -/

section PrefixPorts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The original edge of a prefix port carries the phase of the target
port** on a regular target state: the prefix reading keeps every prefix edge's
original phase and, on regular states, reads every prefix port at its target
port. -/
theorem prefix_port_original_phaseB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : TargetRegularB output leaf state)
    (port : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port) :
    state.1 (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge
          port)) =
      state.1 ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port port)) := by
  have read := actual_build_prefix_frame_source_readbackB output leaf select noTwo n d state
    regular
  have ports := read.2.1 port
  rw [← ports]
  exact (actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d state _).symm

/-- **The majorant of two prefix ports read by a link is the link's factor**
on every regular target state. -/
theorem prefix_ports_majorant_eq_linkFactorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (link : source.molecule.data.incidence.Link)
    (P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
    (reads : LinkReadsB output leaf link
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁))
      ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₂)))
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : TargetRegularB output leaf state) :
    edgeLinkMajorantB d epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P₂))
        state =
      linkFactorB output leaf link state := by
  rw [← linkFactorB_eq_of_reads output leaf link reads state regular]
  unfold edgeLinkMajorantB
  rw [prefix_port_original_phaseB output leaf select noTwo n state regular P₁,
    prefix_port_original_phaseB output leaf select noTwo n state regular P₂]

end PrefixPorts

/-! ## The support of the fold's test is regular -/

section Support

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The support of the fold's Gaussian test is regular**: nonzero of the
test gives nonzero of the weighted restored test, whose support is regular at
every target atom. -/
theorem regular_of_speed_gaussian_ne_zeroB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    TargetRegularB output leaf state := by
  have nonzeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta state ≠ 0 := by
    intro zeroQ
    exact nonzero (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta beta Bq alpha Cv q ell before highest state
        zeroQ)
  exact covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta q ell before highest state nonzeroQ

/-- **Two weights that agree on regular target states agree after the
Gaussian test.** -/
theorem speed_gaussian_mul_congr_of_regularB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (H₁ H₂ : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (same : ∀ state, TargetRegularB output leaf state → H₁ state = H₂ state)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv state * H₁ state =
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv state * H₂ state := by
  by_cases zero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [same state (regular_of_speed_gaussian_ne_zeroB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv q ell before highest state zero)]

end Support

/-! ## An assignment of links to the nodes of a leaf -/

section Assignment

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **An assignment of source links to the actual extended prefix of a leaf**:
a finite set of links consumed at nodes, the node of each (at most one link per
node, every node before the terminal index), and a disjoint finite set of links
consumed at the terminal. -/
structure LinkAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) where
  /-- The links consumed at nodes of the fold. -/
  nodeLinks : Finset source.molecule.data.incidence.Link
  /-- The node at which a link is consumed. -/
  node : source.molecule.data.incidence.Link → ℕ
  /-- The links consumed at the terminal of the fold. -/
  terminalLinks : Finset source.molecule.data.incidence.Link
  /-- No link is consumed twice. -/
  disjoint : Disjoint nodeLinks terminalLinks
  /-- At most one link per node. -/
  unique : ∀ l ∈ nodeLinks, ∀ l' ∈ nodeLinks, node l = node l' → l = l'
  /-- Every node link is consumed before the terminal index. -/
  beforeTerminal : ∀ l ∈ nodeLinks,
    node l < (refinePlanB select (outputMolecule output.word leaf)).length - 1

namespace LinkAssignmentB

variable {output : PerLeafCore constants input} {leaf : Leaf output.word} {select : ℕ → Bool}

/-- All links of the assignment. -/
def links (a : LinkAssignmentB output leaf select) : Finset source.molecule.data.incidence.Link :=
  a.nodeLinks ∪ a.terminalLinks

/-- **The weight of the fold at index `n`**: the product of the factors of the
node links consumed before `n`. -/
def weight (a : LinkAssignmentB output leaf select) (n : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  assignedLinkWeightB a.nodeLinks a.node (linkFactorB output leaf) n

/-- The product of the factors of the terminal links. -/
def terminalFactor (a : LinkAssignmentB output leaf select)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ℝ≥0∞ :=
  ∏ l ∈ a.terminalLinks, linkFactorB output leaf l state

theorem weight_zero (a : LinkAssignmentB output leaf select) :
    a.weight 0 = fun _ => 1 := by
  funext state
  exact assignedLinkWeightB_zero _ _ _ state

theorem weight_succ_of_none (a : LinkAssignmentB output leaf select) (n : ℕ)
    (none : ∀ l ∈ a.nodeLinks, a.node l ≠ n) : a.weight (n + 1) = a.weight n :=
  assignedLinkWeightB_succ_of_none _ _ _ n none

theorem weight_succ_of_link (a : LinkAssignmentB output leaf select) (n : ℕ)
    (l : source.molecule.data.incidence.Link) (member : l ∈ a.nodeLinks) (atNode : a.node l = n) :
    a.weight (n + 1) = fun state => a.weight n state * linkFactorB output leaf l state :=
  assignedLinkWeightB_succ_of_unique _ _ _ n l member atNode
    (fun l' member' same => a.unique l' member' l member (same.trans atNode.symm))

theorem measurable_weight (a : LinkAssignmentB output leaf select) (n : ℕ) :
    Measurable (a.weight n) :=
  measurable_assignedLinkWeightB _ _ _ (fun l => measurable_linkFactorB output leaf l) n

theorem weight_le_one (a : LinkAssignmentB output leaf select) (positive : 0 < epsilon)
    (small : epsilon ≤ 1) (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.weight n state ≤ 1 :=
  assignedLinkWeightB_le_one _ _ _ (fun l x => linkFactorB_le_one output leaf positive small l x)
    n state

theorem measurable_terminalFactor (a : LinkAssignmentB output leaf select) :
    Measurable a.terminalFactor :=
  Finset.measurable_prod _ fun l _ => measurable_linkFactorB output leaf l

theorem terminalFactor_le_one (a : LinkAssignmentB output leaf select) (positive : 0 < epsilon)
    (small : epsilon ≤ 1)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.terminalFactor state ≤ 1 :=
  Finset.prod_le_one' fun l _ => linkFactorB_le_one output leaf positive small l state

/-- **At the terminal index the weight times the terminal factor is the
product of the factors of all links.** -/
theorem weight_terminal_mul (a : LinkAssignmentB output leaf select)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) state *
        a.terminalFactor state =
      ∏ l ∈ a.links, linkFactorB output leaf l state := by
  unfold weight terminalFactor links
  rw [assignedLinkWeightB_of_all_before _ _ _ _ a.beforeTerminal state,
    Finset.prod_union a.disjoint]

end LinkAssignmentB

end Assignment

/-! ## The source link weight of an assignment -/

section SourceWeight

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The source link weight of the links of an assignment, at the restored
state, is the terminal weight of the fold times the terminal factor** on the
support of the fold's Gaussian test. -/
theorem sourceLinkWeightB_restored_eq_assignmentB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (a : LinkAssignmentB output leaf select)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    sourceLinkWeightB input a.links (ActualODeletionContactReconstruction.prefixContactExpansion
        (output.word.trace leaf.1) input.presentations p.epsilon state) =
      a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) state *
        a.terminalFactor state := by
  rw [a.weight_terminal_mul state]
  exact sourceLinkWeightB_restored_eq_targetB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest a.links
    (linkFirstB source.molecule.data) (linkSecondB source.molecule.data)
    (linkEnds_eq_firstB_secondB source.molecule.data) state nonzero

end SourceWeight

end

end Boltzmann.Estimates.Section92ActualLinkAssignmentB
