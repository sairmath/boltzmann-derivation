module

public import Boltzmann.Estimates.Section92ActualLinkDeficitInputB
public import Boltzmann.Estimates.Section92ActualLinkReadOnceB

/-!
# The actual ledger and the actual link assignment of a leaf

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the remark before (9.78)
(printed pp. 88–89), Definition 9.4(3a), (3e), (3f) (pp. 83–84), the
initial-link factor (3.9) (p. 33) and Definition 3.20(1c) (p. 31).

For every leaf of every per-leaf core this module constructs, from the actual
initial links of the leaf target, the data of the link route in which the
empty-end coordinates are integrated first (no node kernel reads them), so that
every matched empty end is paid at the terminal, uniformly in its partner's
position:

* `actualLedgerB`: nothing relocated, the canonical unpaid ends
  (`canonicalUnpaidB`: one root per initial-link tree of atom-free lines);
* `actualAssignmentWithPieceB`, `actualAssignmentB`: the node links are those of
  the canonical assignment (one goodness link per link node, valid with no
  hypothesis by `linkReadOnceB`), the terminal links are the matched links
  (`matchedLinksB`: the link of each linked empty end toward the root of its
  tree, `matchedLinkB`) and the links read at the terminal piece.

## What is proved

* `not_empty_of_linkWitnessReadsB`, `canonical_nodeLink_not_empty`,
  `matchedLink_not_canonical`: a link read by a link node has no empty end (its
  two segments carry port edges), so node links and matched links are
  disjoint; `terminal_link_not_canonical`: a link read by a link node at the
  terminal index is not a node link (read once).
* `matchedPartnerB`, `matchedLink_ends`: a matched link joins its empty end and
  a partner strictly closer to the root (the integration order of the
  empty–empty links).
* `actualAssignmentWithPieceB_link_node`, `actualAssignmentWithPieceB_node_link`:
  every link node consumes its chosen link at its own node, and every node link
  is read by the link node of its node.
* `actualLedgerB_deficit_bounds` (`2 #unpaid ≤ #good`, `2 #unpaid ≤ ρ`) and
  `actualLedgerB_partners`, for a source in `F` or bounded `F^err`.
* `goodEmptyCount_le_actual`: every good empty end is paid by an initial-gain
  mark or a matched link, or is unpaid:
  `#good empty ≤ #onEmpty + #matched links + #unpaid`.
* `terminal_empty_link_ledger_relievedB`: the empty-end part of the terminal
  bound with the relieved factors of a ledger (the ledger form of
  `terminal_empty_link_ledgerB`).

## Nonclaims

The terminal transfer that produces the `ε^υ` of the matched links (the
Tonelli swap of the empty-end coordinates) and the node transfers are not
proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkActualLedgerB

open Classical Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Combinatorics
open Boltzmann.Molecule.RawIncidence
open Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open Section92ActualPrefixBlockReaderB Section92ActualEventDispatchB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkAssignmentB Section92ActualLinkDispatchB Section92ActualLinkReadOnceB
open Section92ActualLinkEmptyLedgerB Section92ActualLinkDeficitAbsorptionB
open Section92ActualLinkEmptyMatchingB
open Section92ActualTerminalEmptyEndMassB
open scoped BigOperators

noncomputable section

/-! ## The partner of a matched end -/

section Partner

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The partner of a matched bottom end**: the other end of its matched link,
one step closer to the root of its initial-link tree. -/
def matchedPartnerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    (output.word.target leaf.1).incidence.BottomEnd :=
  (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).neighbor

/-- The matched link joins the end and its partner. -/
theorem matchedLinkB_ends (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    (output.word.target leaf.1).links.linkEnds (matchedLinkB output leaf b hb) =
      Sym2.mk b (matchedPartnerB output leaf b hb) :=
  (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).connects

/-- The partner is a different bottom end. -/
theorem matchedPartnerB_ne (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    matchedPartnerB output leaf b hb ≠ b :=
  (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).adjacent.ne.symm

/-- The partner lies in the same initial-link tree. -/
theorem matchedPartnerB_same (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    (targetLinkGraphB output leaf).SameComponent b (matchedPartnerB output leaf b hb) :=
  ((targetLinkGraphB output leaf).simpleGraph_reachable_iff _ _).mp
    (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).adjacent.reachable

/-- The partner is strictly closer to the root (the order in which the
empty–empty links are integrated at the terminal). -/
theorem matchedPartnerB_closer (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b) :
    (targetLinkGraphB output leaf).simpleGraph.dist (matchedPartnerB output leaf b hb)
        (rootB output leaf b) <
      (targetLinkGraphB output leaf).simpleGraph.dist b (rootB output leaf b) :=
  (prefDescent (targetLinkGraphB output leaf) (AtomBearingB output leaf) b hb).closer

end Partner

/-! ## Link nodes read links without empty ends -/

section NoEmpty

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A link read by a link node has no empty end**: the witness ports carry
edges of the maximal ov-segments of its two ends, and an empty end is its own
segment without ports. -/
theorem not_empty_of_linkWitnessReadsB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {B : BlockB (output.word.target leaf.1).incidence}
    {l : source.molecule.data.incidence.Link} (reads : LinkWitnessReadsB output leaf B l) :
    ∀ x ∈ (output.word.target leaf.1).links.linkEnds
        (q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l),
      (output.word.target leaf.1).incidence.edgeForm x.1 ≠ .emptyEnd := by
  obtain ⟨e, e', -, readsL⟩ := reads
  have hpath := (output.word.trace leaf.1).target_wellFormed.linePathWellFormed
  have notEmpty : ∀ {f : (output.word.target leaf.1).incidence.Edge},
      (∃ p : (output.word.target leaf.1).incidence.Port,
        (output.word.target leaf.1).incidence.SameMaximalOvSegment
          ((output.word.target leaf.1).incidence.portEdge p) f) →
        (output.word.target leaf.1).incidence.edgeForm f ≠ .emptyEnd := by
    intro f ⟨p, same⟩ empty
    have equal := eq_of_sameMaximalOvSegment_of_emptyEnd hpath empty
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same)
    rw [equal] at empty
    exact (output.word.target leaf.1).incidence.edgeForm_portEdge_ne_emptyEnd hpath p empty
  have firstPort : ∃ p : (output.word.target leaf.1).incidence.Port,
      (output.word.target leaf.1).incidence.SameMaximalOvSegment
        ((output.word.target leaf.1).incidence.portEdge p)
        ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data l).1) := by
    rcases readsL with ⟨first, -⟩ | ⟨-, second⟩
    · exact ⟨e, first⟩
    · exact ⟨e', second⟩
  have secondPort : ∃ p : (output.word.target leaf.1).incidence.Port,
      (output.word.target leaf.1).incidence.SameMaximalOvSegment
        ((output.word.target leaf.1).incidence.portEdge p)
        ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data l).1) := by
    rcases readsL with ⟨-, second⟩ | ⟨first, -⟩
    · exact ⟨e', second⟩
    · exact ⟨e, first⟩
  intro x hx
  rw [q1218_actual_prefix_linkEnds, linkEnds_eq_firstB_secondB, Sym2.map_mk] at hx
  rcases Sym2.mem_iff.mp hx with same | same
  · rw [same, q1218_actual_prefix_bottomEndEdge]
    exact notEmpty firstPort
  · rw [same, q1218_actual_prefix_bottomEndEdge]
    exact notEmpty secondPort

/-- **The canonical node links have no empty end.** -/
theorem canonical_nodeLink_not_empty (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) {l : source.molecule.data.incidence.Link}
    (member : l ∈ (canonicalLinkAssignmentB output leaf select).nodeLinks) :
    ∀ x ∈ (output.word.target leaf.1).links.linkEnds
        (q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l),
      (output.word.target leaf.1).incidence.edgeForm x.1 ≠ .emptyEnd := by
  obtain ⟨n, -, chosen⟩ := (Finset.mem_filter.mp member).2
  obtain ⟨B, -, -, reads⟩ := chosenLinkB_spec output leaf select chosen
  exact not_empty_of_linkWitnessReadsB output leaf reads

end NoEmpty

/-! ## The actual ledger -/

section Ledger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The actual ledger of a leaf**: nothing is relocated (every matched empty
end is paid at the terminal: the empty-end coordinates are integrated first,
uniformly in the partner's position, the empty–empty links in tree order), and
the unpaid ends are the canonical ones, one root per initial-link tree of
atom-free lines. -/
def actualLedgerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : EmptyEndLedgerB output leaf select :=
  EmptyEndLedgerB.ofCanonicalUnpaid output leaf select ∅ (fun _ => 0)
    (Finset.disjoint_empty_left _) (fun e member => absurd member (Finset.notMem_empty e))
    (fun e member => absurd member (Finset.notMem_empty e))

@[simp] theorem actualLedgerB_unpaid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) :
    (actualLedgerB output leaf select).unpaid = canonicalUnpaidB output leaf :=
  rfl

@[simp] theorem actualLedgerB_relocated (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) :
    (actualLedgerB output leaf select).relocated = ∅ :=
  rfl

/-- No node pays a relocated end. -/
@[simp] theorem actualLedgerB_count (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ) :
    (actualLedgerB output leaf select).count n = 0 := by
  unfold EmptyEndLedgerB.count
  rw [actualLedgerB_relocated, Finset.filter_empty, Finset.card_empty]

/-- **The deficit bounds of the actual ledger** (`2 #unpaid ≤ #good`,
`2 #unpaid ≤ ρ`), for a source in `F` or bounded `F^err`. -/
theorem actualLedgerB_deficit_bounds (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters) :
    2 * (actualLedgerB output leaf select).unpaid.card ≤ goodCount input output.word leaf ∧
      2 * (actualLedgerB output leaf select).unpaid.card ≤ source.definition71Rho :=
  canonicalUnpaid_bounds_of_member output leaf member

/-- **The partner certificate of the actual ledger.** -/
def actualLedgerB_partners (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters ∨
      source.ExactIsFErrorRepresentativeBounded parameters) :
    UnpaidPartnersB (actualLedgerB output leaf select) :=
  canonicalUnpaidPartners output leaf (target_not_isDiag output leaf (not_isDiag_of_member member))
    (actualLedgerB output leaf select) rfl

end Ledger

/-! ## The actual link assignment -/

section Assignment

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- A source link matched to a linked empty end that is not a root. -/
def IsMatchedLinkB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (l : source.molecule.data.incidence.Link) : Prop :=
  ∃ (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b),
    (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd ∧ LinkedB output leaf b ∧
      matchedLinkB output leaf b hb = q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l

/-- **The matched links**: one per linked empty end that is not the root of its
initial-link tree (distinct by `matchedLinkB_injective`). -/
def matchedLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Finset source.molecule.data.incidence.Link :=
  Finset.univ.filter (IsMatchedLinkB output leaf)

theorem mem_matchedLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (l : source.molecule.data.incidence.Link) :
    l ∈ matchedLinksB output leaf ↔ IsMatchedLinkB output leaf l := by
  unfold matchedLinksB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **A matched link joins its empty end and the partner one step closer to the
root** (the integration order of the empty–empty links). -/
theorem matchedLink_ends (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {l : source.molecule.data.incidence.Link} (h : IsMatchedLinkB output leaf l) :
    ∃ (b : (output.word.target leaf.1).incidence.BottomEnd) (hb : b ≠ rootB output leaf b),
      (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd ∧
      (output.word.target leaf.1).links.linkEnds
          (q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l) =
        Sym2.mk b (matchedPartnerB output leaf b hb) ∧
      (targetLinkGraphB output leaf).simpleGraph.dist (matchedPartnerB output leaf b hb)
          (rootB output leaf b) <
        (targetLinkGraphB output leaf).simpleGraph.dist b (rootB output leaf b) := by
  obtain ⟨b, hb, empty, -, matched⟩ := h
  refine ⟨b, hb, empty, ?_, matchedPartnerB_closer output leaf b hb⟩
  rw [← matched]
  exact matchedLinkB_ends output leaf b hb

/-- **A matched link is not a node link of the canonical assignment**: it has an
empty end, a link read by a link node has none. -/
theorem matchedLink_not_canonical (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {l : source.molecule.data.incidence.Link}
    (h : IsMatchedLinkB output leaf l) :
    l ∉ (canonicalLinkAssignmentB output leaf select).nodeLinks := by
  intro canonical
  obtain ⟨b, hb, empty, -, matched⟩ := h
  have member : b ∈ (output.word.target leaf.1).links.linkEnds
      (q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l) := by
    rw [← matched]
    exact mem_matchedLinkB output leaf b hb
  exact canonical_nodeLink_not_empty output leaf select canonical b member empty

/-- **A link read by a link node at the terminal index (the first block of the
plan) is not a node link of the canonical assignment** (`linkReadOnceB`). -/
theorem terminal_link_not_canonical (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) {B : BlockB (output.word.target leaf.1).incidence}
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[
      (refinePlanB select (outputMolecule output.word leaf)).length - 1]? = some B)
    (node : LinkNodeB output leaf B) {l : source.molecule.data.incidence.Link}
    (reads : LinkWitnessReadsB output leaf B l) :
    l ∉ (canonicalLinkAssignmentB output leaf select).nodeLinks := by
  intro canonical
  obtain ⟨n, below, chosen⟩ := (Finset.mem_filter.mp canonical).2
  obtain ⟨B', block', node', reads'⟩ := chosenLinkB_spec output leaf select chosen
  have same := linkReadOnceB output leaf select n _ B' B l block' block node' node reads' reads
  omega

/-- **The actual multi-link assignment of a leaf**, with a finite set of links
read at the terminal piece (disjoint from the node links): the node links are
those of the canonical assignment (one goodness link per link node, valid by
`linkReadOnceB`, none with an empty end) and the terminal links are the matched
links and the piece links. -/
def actualAssignmentWithPieceB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (pieceLinks : Finset source.molecule.data.incidence.Link)
    (disjointPiece : Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks pieceLinks) :
    MultiLinkAssignmentB output leaf select where
  nodeLinks := (canonicalLinkAssignmentB output leaf select).nodeLinks
  node := (canonicalLinkAssignmentB output leaf select).node
  terminalLinks := matchedLinksB output leaf ∪ pieceLinks
  disjoint := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, disjointPiece⟩
    rw [Finset.disjoint_right]
    intro l matched
    exact matchedLink_not_canonical output leaf select ((mem_matchedLinksB output leaf l).mp matched)
  beforeTerminal := (canonicalLinkAssignmentB output leaf select).beforeTerminal

/-- **The actual multi-link assignment of a leaf** with no piece link. -/
def actualAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : MultiLinkAssignmentB output leaf select :=
  actualAssignmentWithPieceB output leaf select ∅ (Finset.disjoint_empty_right _)

/-- The node weights of the actual assignment are those of the canonical
assignment: no matched or piece link is consumed at a node. -/
theorem actualAssignmentWithPieceB_weight (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (pieceLinks : Finset source.molecule.data.incidence.Link)
    (disjointPiece : Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks pieceLinks) :
    (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).weight =
      (canonicalLinkAssignmentB output leaf select).weight :=
  rfl

@[simp] theorem actualAssignmentWithPieceB_terminalLinks (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (pieceLinks : Finset source.molecule.data.incidence.Link)
    (disjointPiece : Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks pieceLinks) :
    (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).terminalLinks =
      matchedLinksB output leaf ∪ pieceLinks :=
  rfl

/-- **Every link node before the terminal index consumes its chosen link at its
own node.** -/
theorem actualAssignmentWithPieceB_link_node (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (pieceLinks : Finset source.molecule.data.incidence.Link)
    (disjointPiece : Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks pieceLinks)
    (n : ℕ) (below : n < (refinePlanB select (outputMolecule output.word leaf)).length - 1)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : LinkNodeB output leaf B) :
    ∃ l ∈ (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).nodeLinks,
      (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).node l = n ∧
        LinkWitnessReadsB output leaf B l := by
  have valid := canonicalLinkAssignmentB_valid_of_core output leaf select
  obtain ⟨l, member, atNode⟩ := valid.covers n below B block node
  obtain ⟨B', block', -, reads⟩ := valid.atLinkNodes l member
  rw [atNode, block] at block'
  obtain rfl := Option.some.inj block'
  exact ⟨l, member, atNode, reads⟩

theorem actualAssignmentB_link_node (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool) (n : ℕ)
    (below : n < (refinePlanB select (outputMolecule output.word leaf)).length - 1)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (node : LinkNodeB output leaf B) :
    ∃ l ∈ (actualAssignmentB output leaf select).nodeLinks,
      (actualAssignmentB output leaf select).node l = n ∧ LinkWitnessReadsB output leaf B l :=
  actualAssignmentWithPieceB_link_node output leaf select ∅ _ n below B block node

/-- **Every node link of the actual assignment sits at a link node whose witness
reads it.** -/
theorem actualAssignmentWithPieceB_node_link (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (pieceLinks : Finset source.molecule.data.incidence.Link)
    (disjointPiece : Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks pieceLinks)
    {l : source.molecule.data.incidence.Link}
    (member : l ∈ (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).nodeLinks) :
    ∃ B, (refinePlanB select (outputMolecule output.word leaf)).reverse[
        (actualAssignmentWithPieceB output leaf select pieceLinks disjointPiece).node l]? = some B ∧
      LinkNodeB output leaf B ∧ LinkWitnessReadsB output leaf B l :=
  (canonicalLinkAssignmentB_valid_of_core output leaf select).atLinkNodes l member

end Assignment

/-! ## Every good empty end is paid or unpaid -/

section Count

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every good empty end is paid by an initial-gain mark or a matched link, or
is unpaid**: `#good empty ≤ #onEmpty + #matched links + #unpaid`. -/
theorem goodEmptyCount_le_actual (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (matchedLinksB output leaf).card + (canonicalUnpaidB output leaf).card := by
  classical
  unfold goodEmptyCount
  set M := (output.word.target leaf.1).incidence with MDef
  set trace := output.word.trace leaf.1 with traceDef
  have hpath := trace.target_wellFormed.linePathWellFormed
  -- the gain-marked good empty ends
  set marked := (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).map
    (Function.Embedding.subtype _) with markedDef
  -- the matched ends
  set matchedEnds := M.edgeFinset.filter fun e =>
    ∃ (he : M.IsBottomEnd e) (hb : (⟨e, he⟩ : M.BottomEnd) ≠ rootB output leaf ⟨e, he⟩),
      M.edgeForm e = .emptyEnd ∧ LinkedB output leaf ⟨e, he⟩ with matchedEndsDef
  have cover : (M.edgeFinset.filter fun edge =>
      InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) edge) ⊆
      marked ∪ matchedEnds ∪ canonicalUnpaidB output leaf := by
    intro e member
    rw [Finset.mem_filter] at member
    rcases member.2 with ⟨empty, e', b0, b0', link, hb0, hb0', ends, same, -⟩ | ⟨empty, gain⟩
    · -- a linked empty end
      have he : M.IsBottomEnd e := M.isBottomEnd_of_emptyEnd empty
      have eq0 : e = b0 := eq_of_sameMaximalOvSegment_of_emptyEnd hpath empty same
      have linked : LinkedB output leaf ⟨e, he⟩ := by
        refine ⟨link, ?_⟩
        change (output.word.target leaf.1).links.linkEnds link = Sym2.mk ⟨b0, hb0⟩ ⟨b0', hb0'⟩
          at ends
        rw [ends]
        have : (⟨e, he⟩ : M.BottomEnd) = ⟨b0, hb0⟩ := Subtype.ext eq0
        rw [this]
        exact Sym2.mem_mk_left _ _
      by_cases root : (⟨e, he⟩ : M.BottomEnd) = rootB output leaf ⟨e, he⟩
      · exact Finset.mem_union_right _
          ((mem_canonicalUnpaidB output leaf e).mpr ⟨he, empty, linked, root⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [matchedEndsDef, Finset.mem_filter]
        exact ⟨by simp [RawIncidence.edgeFinset], he, root, empty, linked⟩
    · -- a gain-marked empty end
      obtain ⟨bottom, bottomMember, bottomEdge⟩ := gain
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [markedDef, Finset.mem_map]
      refine ⟨bottom, ?_, bottomEdge⟩
      unfold InitialGainAllocation.onEmpty
      rw [Finset.mem_filter]
      exact ⟨bottomMember, bottomEdge ▸ empty⟩
  -- the matched ends inject into the matched links
  have memSpec : ∀ e ∈ matchedEnds, ∃ (he : M.IsBottomEnd e)
      (_hb : (⟨e, he⟩ : M.BottomEnd) ≠ rootB output leaf ⟨e, he⟩), True := by
    intro e member
    rw [matchedEndsDef, Finset.mem_filter] at member
    obtain ⟨-, he, hb, -⟩ := member
    exact ⟨he, hb, trivial⟩
  let g : matchedEnds → source.molecule.data.incidence.Link := fun x =>
    (q1218_actual_prefix_linkEquiv trace).symm
      (matchedLinkB output leaf ⟨x.1, Classical.choose (memSpec x.1 x.2)⟩
        (Classical.choose (Classical.choose_spec (memSpec x.1 x.2))))
  have matchedCard : matchedEnds.card ≤ (matchedLinksB output leaf).card := by
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn g
    · intro x _
      obtain ⟨-, he, hb, empty, linked⟩ := Finset.mem_filter.mp x.2
      rw [Finset.mem_coe, mem_matchedLinksB]
      exact ⟨⟨x.1, he⟩, hb, empty, linked, by rw [Equiv.apply_symm_apply]⟩
    · intro x _ y _ same
      have links := (q1218_actual_prefix_linkEquiv trace).symm.injective same
      exact Subtype.ext (congrArg
        (Subtype.val : (output.word.target leaf.1).incidence.BottomEnd →
          (output.word.target leaf.1).incidence.Edge)
        (matchedLinkB_injective output leaf _ _ links))
  have markedCard : marked.card = (InitialGainAllocation.onEmpty
      (inheritedGain output.word leaf)).card := Finset.card_map _
  have bound := Finset.card_le_card cover
  have unions := (Finset.card_union_le (marked ∪ matchedEnds) (canonicalUnpaidB output leaf)).trans
    (Nat.add_le_add_right (Finset.card_union_le marked matchedEnds) _)
  have final : (M.edgeFinset.filter fun edge =>
      InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) edge).card ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (matchedLinksB output leaf).card + (canonicalUnpaidB output leaf).card := by
    omega
  exact final

end Count

/-! ## The terminal ledger with relieved factors -/

section TerminalLedger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The empty-end part of the terminal bound with the relieved factors of a
ledger** (the ledger form of `terminal_empty_link_ledgerB`): if every good
empty end is relocated, unpaid, initial-gain marked, or one of `k ≤ #ee` ends
paid at the terminal, and `c₁ ≥ 2`, the empty-end weight times the empty-end
masses times `(2 ε^υ)^k` is at most `(c₁ |log ε|^K₁)^#ee` times the relieved
empty-end factors. -/
theorem terminal_empty_link_ledger_relievedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {select : ℕ → Bool} (ledger : EmptyEndLedgerB output leaf select)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (logOne : 1 ≤ |Real.log epsilon|) (c₁ K₁ : ℝ) (two_le_c₁ : 2 ≤ c₁) (Cx Cv : ℝ)
    (exponent : emptyEndLogExponent d Cx Cv ≤ K₁) (k : ℕ)
    (kLe : k ≤ RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card + k +
        ledger.relocated.card + ledger.unpaid.card) :
    emptyGainWeightCore output leaf * (emptyEndMass d epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
      (2 * RawIncidence.farThreshold d epsilon) ^ k) ≤
      (c₁ * |Real.log epsilon| ^ K₁) ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e := by
  set L := |Real.log epsilon| with LDef
  set ee := RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence
    with eeDef
  set good := goodEmptyCount input output.word leaf with goodDef
  set marks := (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card with marksDef
  set r := ledger.relocated.card + ledger.unpaid.card with rDef
  have positiveL : 0 < L := zero_lt_one.trans_le logOne
  set u := epsilon ^ RawIncidence.upsilon d with uDef
  have uPositive : 0 < u := Real.rpow_pos_of_pos positive _
  have uOne : u ≤ 1 := Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le
  -- the relieved product
  have whole := ledger.prod_emptyEndFactorCore_eq
  rw [emptyEndFactorCore_prod output leaf positive] at whole
  have relieved : ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e =
      (epsilon ^ (-((d : ℝ) - 1))) ^ ee * u ^ good / u ^ r := by
    have badPower : epsilon ^ (-((d : ℝ) - 1) * (ee : ℝ)) = (epsilon ^ (-((d : ℝ) - 1))) ^ ee :=
      Real.rpow_mul_natCast positive.le _ _
    have goodPower : epsilon ^ (RawIncidence.upsilon d * (good : ℝ)) = u ^ good :=
      Real.rpow_mul_natCast positive.le _ _
    rw [badPower, goodPower] at whole
    rw [whole, mul_div_cancel_right₀ _ (pow_pos uPositive r).ne']
  have weightEq : emptyGainWeightCore output leaf = u ^ marks := rfl
  have farEq : RawIncidence.farThreshold d epsilon = u := rfl
  rw [relieved, weightEq, farEq]
  unfold emptyEndMass
  have bNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have logNonnegative : 0 ≤ L ^ emptyEndLogExponent d Cx Cv := Real.rpow_nonneg positiveL.le _
  -- the gains: `u^marks u^k u^r ≤ u^good`
  have gains : u ^ marks * u ^ k * u ^ r ≤ u ^ good := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one uPositive.le uOne (by omega)
  have logs : 2 ^ k * (L ^ emptyEndLogExponent d Cx Cv) ^ ee ≤ (c₁ * L ^ K₁) ^ ee := by
    rw [mul_pow]
    apply mul_le_mul
    · calc (2 : ℝ) ^ k ≤ 2 ^ ee := pow_le_pow_right₀ (by norm_num) kLe
        _ ≤ c₁ ^ ee := pow_le_pow_left₀ (by norm_num) two_le_c₁ ee
    · exact pow_le_pow_left₀ logNonnegative (Real.rpow_le_rpow_of_exponent_le logOne exponent) ee
    · exact pow_nonneg logNonnegative ee
    · exact pow_nonneg (by linarith) ee
  have urPositive : 0 < u ^ r := pow_pos uPositive r
  rw [mul_div_assoc', le_div_iff₀ urPositive]
  calc u ^ marks * ((epsilon ^ (-((d : ℝ) - 1)) * L ^ emptyEndLogExponent d Cx Cv) ^ ee *
        (2 * u) ^ k) * u ^ r
      = (epsilon ^ (-((d : ℝ) - 1))) ^ ee * (u ^ marks * u ^ k * u ^ r) *
          (2 ^ k * (L ^ emptyEndLogExponent d Cx Cv) ^ ee) := by ring
    _ ≤ (epsilon ^ (-((d : ℝ) - 1))) ^ ee * u ^ good * (c₁ * L ^ K₁) ^ ee :=
        mul_le_mul (mul_le_mul_of_nonneg_left gains (pow_nonneg bNonnegative ee)) logs
          (mul_nonneg (pow_nonneg (by norm_num) k) (pow_nonneg logNonnegative ee))
          (mul_nonneg (pow_nonneg bNonnegative ee) (pow_nonneg uPositive.le good))
    _ = (c₁ * L ^ K₁) ^ ee * ((epsilon ^ (-((d : ℝ) - 1))) ^ ee * u ^ good) := by ring

end TerminalLedger

end

end Boltzmann.Estimates.Section92ActualLinkActualLedgerB
