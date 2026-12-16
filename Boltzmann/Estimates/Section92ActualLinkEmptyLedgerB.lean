module

public import Boltzmann.Estimates.Section92ActualLinkWeightedSectorB

/-!
# The global once-gain ledger of the good empty ends

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80), the local bounds (9.78)–(9.79)
and the per-leaf (9.81) (printed pp. 88–90); Definition 9.4(2b), (3f) (pp.
83–84) and the remark before (9.78) (p. 89); the initial-link factor (3.9)
(p. 33).

E5's Step 3 (`sector_constant_le_nineEightyOneB`) books the gain `ε^υ` of a good
empty end (Definition 9.4(3f)) on the empty-end factor of the TERMINAL bound.
Two situations do not fit that per-block ledger:

* an empty end linked to an edge of a block peeled at an earlier node `n`: the
  fold integrates the empty ends last, so the link majorant meets its
  partner's variable at node `n`, and the gain `ε^υ` is produced there, by the
  node transfer;
* a good empty end whose gain is not produced at all (an atom-free link tree:
  `k` atom-free lines joined by `k - 1` initial links are `k` good empty ends
  with `k - 1` link factors; see `CC_LINK_ACCOUNTING_ANALYSIS.md`).

This module implements the global ledger and makes it consumable by the per-leaf
route. (The actual ledger of a leaf, `Section92ActualLinkActualLedgerB`, relocates
nothing: the empty-end coordinates are integrated first, so every matched empty
end is paid at the terminal; the relocation clause covers the node payment as
well.)

## What is proved

* `MultiLinkAssignmentB`: a link assignment that may consume SEVERAL links at
  one node (a node may pay its own link and the links of empty ends to its
  edges); `LinkAssignmentB.toMultiB` embeds the one-link assignments with the
  same weights; `sourceLinkWeightB_restored_eq_multiB`,
  `wordPairing_multiLink_weighted_le_terminal_costB`: its weighted sector bound.
* `EmptyEndLedgerB`: a finite set `relocated` of good empty ends with the node
  `payer e` paying each, and a disjoint set `unpaid` of good empty ends whose
  gain is not produced; `relievedFactor`: the empty-end factor with the `ε^υ`
  of the relocated and unpaid ends removed (`prod_emptyEndFactorCore_eq`).
* `sector_constant_le_nineEightyOneB_ledger`: **the global ledger of Step 3.**
  A node of the Definition 9.4 plan paying `k` relocated ends may cost, besides
  its usual bound, `(c₁ |log ε|^K₁ ε^υ)^k` (one logarithmic loss per relocated
  end), and the terminal is bounded with the relieved empty-end factors. Then
  the sector constant is at most
  `((Bq+1)^2)^m |log ε|^(((2K₁+1)(2C954+1)+C954)(#good+ρ)) ε^(υ(#good - #unpaid) - (d-1)#bad)`:
  the original Step 3 applied to the virtual costs `cost n / (c₁|log ε|^K₁ ε^υ)^k`
  and the terminal cost `t · (c₁|log ε|^K₁ ε^υ)^#relocated · (ε^υ)^#unpaid`
  with the constants `c₁²`, `2K₁` (the relocated logarithms are moved to the
  terminal, `#relocated ≤ #ee`).
* `exists_actual_word_981_capped_per_leaf_of_sectorB`: the per-leaf (9.81)
  assembly from a per-leaf sector bound and ANY sector-constant bound of the
  shape `((Bq+1)^2)^m |log ε|^(Ks(#good+ρ)) ε^(e leaf)` (the proof of
  `exists_actual_word_981_capped_per_leaf_weightedB` with Step 3 factored out).
* `exists_actual_word_981_capped_per_leaf_ledgerB`: the per-leaf (9.81) bound
  from multi-link weighted transfers and the ledger bounds, with exponent
  `υ(#good - #unpaid) - (d-1)#bad`.
* `LedgerWeightedNodeTerminalTransfersInput`,
  `cappedLeafSumInput_of_ledgerTransfers`: the ledger input of the final
  Section 9.2 assembly with NO unpaid end supplies `CappedLeafSumInput`.

## Nonclaims

No node or terminal transfer is produced. With unpaid ends the per-leaf bound
has the deficit exponent and does not match `CappedLeafSumInput`; its absorption
is `Section92ActualLinkDeficitAbsorptionB`, the deficit input
`Section92ActualLinkDeficitInputB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkEmptyLedgerB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualWordPairingB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedPaymentB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB
open scoped ENNReal BigOperators

noncomputable section

/-! ## Several links at one node -/

section Multi

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A link assignment that may consume several links at one node**: a finite
set of links consumed at nodes, the node of each (every node before the
terminal index), and a disjoint finite set of links consumed at the terminal.
A node may consume its own goodness link together with the links of empty ends
whose partner it integrates. -/
structure MultiLinkAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) where
  /-- The links consumed at nodes of the fold. -/
  nodeLinks : Finset source.molecule.data.incidence.Link
  /-- The node at which a link is consumed. -/
  node : source.molecule.data.incidence.Link → ℕ
  /-- The links consumed at the terminal of the fold. -/
  terminalLinks : Finset source.molecule.data.incidence.Link
  /-- No link is consumed twice. -/
  disjoint : Disjoint nodeLinks terminalLinks
  /-- Every node link is consumed before the terminal index. -/
  beforeTerminal : ∀ l ∈ nodeLinks,
    node l < (refinePlanB select (outputMolecule output.word leaf)).length - 1

namespace MultiLinkAssignmentB

variable {output : PerLeafCore constants input} {leaf : Leaf output.word} {select : ℕ → Bool}

/-- All links of the assignment. -/
def links (a : MultiLinkAssignmentB output leaf select) :
    Finset source.molecule.data.incidence.Link :=
  a.nodeLinks ∪ a.terminalLinks

/-- The weight of the fold at index `n`: the product of the factors of the node
links consumed before `n`. -/
def weight (a : MultiLinkAssignmentB output leaf select) (n : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  assignedLinkWeightB a.nodeLinks a.node (linkFactorB output leaf) n

/-- The product of the factors of the terminal links. -/
def terminalFactor (a : MultiLinkAssignmentB output leaf select)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ℝ≥0∞ :=
  ∏ l ∈ a.terminalLinks, linkFactorB output leaf l state

theorem weight_zero (a : MultiLinkAssignmentB output leaf select) :
    a.weight 0 = fun _ => 1 := by
  funext state
  exact assignedLinkWeightB_zero _ _ _ state

/-- **At node `n` the weight gains the factors of all links consumed there.** -/
theorem weight_succ (a : MultiLinkAssignmentB output leaf select) (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.weight (n + 1) state = a.weight n state *
      ∏ l ∈ a.nodeLinks.filter (fun l => a.node l = n), linkFactorB output leaf l state := by
  unfold weight assignedLinkWeightB
  rw [← Finset.prod_union]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨member, before⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | equal
      · exact Or.inl ⟨member, earlier⟩
      · exact Or.inr ⟨member, equal⟩
    · rintro (⟨member, earlier⟩ | ⟨member, equal⟩)
      · exact ⟨member, Nat.lt_succ_of_lt earlier⟩
      · exact ⟨member, equal ▸ Nat.lt_succ_self _⟩
  · rw [Finset.disjoint_filter]
    intro l _ earlier equal
    omega

theorem measurable_weight (a : MultiLinkAssignmentB output leaf select) (n : ℕ) :
    Measurable (a.weight n) :=
  measurable_assignedLinkWeightB _ _ _ (fun l => measurable_linkFactorB output leaf l) n

theorem weight_le_one (a : MultiLinkAssignmentB output leaf select) (positive : 0 < epsilon)
    (small : epsilon ≤ 1) (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.weight n state ≤ 1 :=
  assignedLinkWeightB_le_one _ _ _ (fun l x => linkFactorB_le_one output leaf positive small l x)
    n state

theorem terminalFactor_le_one (a : MultiLinkAssignmentB output leaf select)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.terminalFactor state ≤ 1 :=
  Finset.prod_le_one fun l _ => linkFactorB_le_one output leaf positive small l state

/-- At the terminal index the weight times the terminal factor is the product of
the factors of all links. -/
theorem weight_terminal_mul (a : MultiLinkAssignmentB output leaf select)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) state *
        a.terminalFactor state =
      ∏ l ∈ a.links, linkFactorB output leaf l state := by
  unfold weight terminalFactor links
  rw [assignedLinkWeightB_of_all_before _ _ _ _ a.beforeTerminal state,
    Finset.prod_union a.disjoint]

end MultiLinkAssignmentB

/-- **A one-link assignment is a multi-link assignment with the same weights.** -/
def _root_.Boltzmann.Estimates.Section92ActualLinkAssignmentB.LinkAssignmentB.toMultiB
    {output : PerLeafCore constants input} {leaf : Leaf output.word} {select : ℕ → Bool}
    (a : LinkAssignmentB output leaf select) : MultiLinkAssignmentB output leaf select :=
  ⟨a.nodeLinks, a.node, a.terminalLinks, a.disjoint, a.beforeTerminal⟩

theorem toMultiB_weight {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} (a : LinkAssignmentB output leaf select) :
    a.toMultiB.weight = a.weight :=
  rfl

theorem toMultiB_terminalFactor {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} (a : LinkAssignmentB output leaf select) :
    a.toMultiB.terminalFactor = a.terminalFactor :=
  rfl

theorem toMultiB_links {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} (a : LinkAssignmentB output leaf select) :
    a.toMultiB.links = a.links :=
  rfl

end Multi

/-! ## The weighted sector bound of a multi-link assignment -/

section MultiSector

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The source link weight of a multi-link assignment at the restored state is
its terminal weight times its terminal factor, on the support of the fold's
test (`sourceLinkWeightB_restored_eq_assignmentB` without uniqueness). -/
theorem sourceLinkWeightB_restored_eq_multiB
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
    (a : MultiLinkAssignmentB output leaf select)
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

/-- **The weighted sector bound of a leaf for a multi-link assignment** (the
statement of `wordPairing_link_weighted_le_terminal_costB` without the one-link
restriction). -/
theorem wordPairing_multiLink_weighted_le_terminal_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ) (a : MultiLinkAssignmentB output leaf select)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n) (a.weight (n + 1))
        n more (cost n))
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
        a.terminalFactor t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (fun obs => sourceLinkWeightB input a.links obs.2 *
            Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
              p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
                alpha Cv obs) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations schedule theta
  rw [wordPairing_link_weighted_eq_unweightedB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest a.links]
  have same : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq alpha Cv obs.2 *
        sourceLinkWeightB input a.links (ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon obs.2)) =
      (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2 *
          a.terminalFactor obs.2)) := by
    funext obs
    by_cases zero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [sourceLinkWeightB_restored_eq_multiB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest a obs.2 zero]
  rw [same]
  exact actual_word_sector_le_weighted_terminal_costB p hd two f0 finite output leaf select noTwo
    beta betaNonnegative gamma gammaUpper q ell before highest Bq Cv a.weight
    (fun original => (congrFun a.weight_zero original).le) cost transfer a.terminalFactor t
    terminal alpha choices orientations schedule theta

end MultiSector

/-! ## The ledger of the good empty ends -/

section Ledger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The global ledger of the good empty ends of a leaf.** `relocated`: good
empty ends whose gain `ε^υ` is produced at the node `payer e` (the node that
integrates the partner of its link); `unpaid`: good empty ends whose gain is
not produced (the deficit). Every other good empty end is paid at the terminal
(an initial-gain mark or a terminal link). -/
structure EmptyEndLedgerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) where
  /-- The good empty ends paid at nodes. -/
  relocated : Finset (output.word.target leaf.1).incidence.Edge
  /-- The node paying a relocated end. -/
  payer : (output.word.target leaf.1).incidence.Edge → ℕ
  /-- The good empty ends whose gain is not produced. -/
  unpaid : Finset (output.word.target leaf.1).incidence.Edge
  /-- No end is relocated and unpaid. -/
  disjoint : Disjoint relocated unpaid
  /-- Relocated and unpaid ends are good empty ends. -/
  goodEmpty : ∀ e ∈ relocated ∪ unpaid,
    (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
      InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) e
  /-- Every payer is a node before the terminal index. -/
  beforeTerminal : ∀ e ∈ relocated,
    payer e < (refinePlanB select (outputMolecule output.word leaf)).length - 1

namespace EmptyEndLedgerB

variable {output : PerLeafCore constants input} {leaf : Leaf output.word} {select : ℕ → Bool}

/-- The number of relocated ends paid at node `n`. -/
def count (ledger : EmptyEndLedgerB output leaf select) (n : ℕ) : ℕ :=
  (ledger.relocated.filter fun e => ledger.payer e = n).card

/-- **The relieved empty-end factor**: `ε^{-(d-1)}` (bad, not good) at a
relocated or unpaid end, the factor of (9.79) elsewhere. -/
def relievedFactor (ledger : EmptyEndLedgerB output leaf select)
    (e : (output.word.target leaf.1).incidence.Edge) : ℝ :=
  if e ∈ ledger.relocated ∪ ledger.unpaid then epsilon ^ (-((d : ℝ) - 1))
  else emptyEndFactorCore output leaf e

/-- The empty ledger: nothing relocated, nothing unpaid. -/
def empty (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : EmptyEndLedgerB output leaf select where
  relocated := ∅
  payer := fun _ => 0
  unpaid := ∅
  disjoint := Finset.disjoint_empty_left _
  goodEmpty := by simp
  beforeTerminal := by simp

theorem empty_relievedFactor (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (e : (output.word.target leaf.1).incidence.Edge) :
    (empty output leaf select).relievedFactor e = emptyEndFactorCore output leaf e := by
  unfold relievedFactor empty
  simp

theorem empty_count (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) : (empty output leaf select).count n = 0 := by
  unfold count empty
  simp

/-- **The empty-end product is the relieved product times one `ε^υ` per
relocated or unpaid end.** -/
theorem prod_emptyEndFactorCore_eq (ledger : EmptyEndLedgerB output leaf select) :
    ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e =
      (∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e) *
        (epsilon ^ upsilon d) ^ (ledger.relocated.card + ledger.unpaid.card) := by
  classical
  have termwise : ∀ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
      emptyEndFactorCore output leaf e = ledger.relievedFactor e *
        (if e ∈ ledger.relocated ∪ ledger.unpaid then epsilon ^ upsilon d else 1) := by
    intro e _
    unfold relievedFactor
    by_cases member : e ∈ ledger.relocated ∪ ledger.unpaid
    · rw [ite_eq_left member, ite_eq_left member]
      obtain ⟨empty, good⟩ := ledger.goodEmpty e member
      unfold emptyEndFactorCore
      rw [ite_eq_left empty, ite_eq_left good]
    · rw [ite_eq_right member, ite_eq_right member, mul_one]
  rw [Finset.prod_congr rfl termwise, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.prod_const]
  congr 2
  have whole : (output.word.target leaf.1).incidence.edgeFinset ∩
      (ledger.relocated ∪ ledger.unpaid) = ledger.relocated ∪ ledger.unpaid := by
    apply Finset.inter_eq_right.mpr
    intro e _
    simp [RawIncidence.edgeFinset]
  rw [whole, Finset.card_union_of_disjoint ledger.disjoint]

/-- The counts of the nodes add up to the relocated ends. -/
theorem sum_count (ledger : EmptyEndLedgerB output leaf select) :
    ∑ n ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
      ledger.count n = ledger.relocated.card := by
  classical
  unfold count
  exact (Finset.card_eq_sum_card_fiberwise (fun e he =>
    Finset.mem_range.mpr (ledger.beforeTerminal e he))).symm

/-- Relocated and unpaid ends are empty ends. -/
theorem card_relocated_union_unpaid_le (ledger : EmptyEndLedgerB output leaf select) :
    (ledger.relocated ∪ ledger.unpaid).card ≤
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  classical
  unfold GoodnessContext.emptyEndCount
  apply Finset.card_le_card
  intro e member
  rw [Finset.mem_filter]
  exact ⟨by simp [RawIncidence.edgeFinset], (ledger.goodEmpty e member).1⟩

theorem card_relocated_le (ledger : EmptyEndLedgerB output leaf select) :
    ledger.relocated.card ≤
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence :=
  (Finset.card_le_card Finset.subset_union_left).trans ledger.card_relocated_union_unpaid_le

theorem card_unpaid_le (ledger : EmptyEndLedgerB output leaf select) :
    ledger.unpaid.card ≤
      GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence :=
  (Finset.card_le_card Finset.subset_union_right).trans ledger.card_relocated_union_unpaid_le

theorem relievedFactor_nonneg (ledger : EmptyEndLedgerB output leaf select)
    (positive : 0 < epsilon) (e : (output.word.target leaf.1).incidence.Edge) :
    0 ≤ ledger.relievedFactor e := by
  unfold relievedFactor
  split_ifs
  · exact Real.rpow_nonneg positive.le _
  · unfold emptyEndFactorCore
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg positive.le _) (Real.rpow_nonneg positive.le _)
    · exact mul_nonneg (Real.rpow_nonneg positive.le _) zero_le_one
    · exact zero_le_one

end EmptyEndLedgerB

/-- **Virtual costs.** Dividing every node cost by a positive real and
multiplying the product of the divisors back gives the node product. -/
theorem prod_div_mul_ofReal_prod (N : ℕ) (cost : ℕ → ℝ≥0∞) (μ : ℕ → ℝ) (pos : ∀ j, 0 < μ j) :
    (∏ j ∈ Finset.range N, cost j / ENNReal.ofReal (μ j)) *
        ENNReal.ofReal (∏ j ∈ Finset.range N, μ j) =
      ∏ j ∈ Finset.range N, cost j := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (pos j).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (pos j)).ne' ENNReal.ofReal_ne_top

end Ledger

/-! ## Step 3 with the global ledger -/

section LedgerStep

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **E5's Step 3 with the global ledger of the good empty ends.** With the
Definition 9.4 selection, a ledger whose relocated ends are paid at the nodes
`payer e`, `u = c₁ |log ε|^K₁ ε^υ` and `k n` the number of relocated ends paid at
node `n`: let every unit node cost at most `u ^ k n`; let every other node,
weighted by the gain weight of its block, cost at most `c₁ |log ε|^K₁` times its
(9.78) factor times `u ^ k n`; and let the terminal, weighted as in
`sector_constant_le_nineEightyOneB`, cost at most `(c₁ |log ε|^K₁)^(1 + #ee)`
times the factor of the first block and the RELIEVED empty-end factors (no
`ε^υ` at a relocated or unpaid end). Then, with `c₁² ≤ |log ε|`, the restored
source constant times the node costs times the terminal cost is at most
`((Bq+1)^2)^m |log ε|^(((2K₁+1)(2C954+1)+C954)(#good+ρ)) ε^(υ(#good - #unpaid) - (d-1)#bad)`.
The proof applies `sector_constant_le_nineEightyOneB` at `c₁²`, `2K₁` to the
virtual node costs `cost n / u ^ k n` and the virtual terminal cost
`t · u^#relocated · (ε^υ)^#unpaid`: each relocated gain and its logarithm are
moved from its node to the terminal (`#relocated ≤ #ee`), and the unpaid gains
are divided out at the end. -/
theorem sector_constant_le_nineEightyOneB_ledger
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (ledger : EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (K₁Nonnegative : 0 ≤ K₁)
    (logLarge : c₁ ^ 2 ≤ |Real.log epsilon|) (BqLog : Bq + 1 ≤ |Real.log epsilon|) (C954 : ℕ)
    (cost : ℕ → ℝ≥0∞) (t : ℝ≥0∞)
    (unitNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
        cost n ≤ ENNReal.ofReal ((c₁ * |Real.log epsilon| ^ K₁ * epsilon ^ upsilon d) ^
          ledger.count n))
    (lossNodes : ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1,
      PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
        ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) n) *
            cost n ≤
          ENNReal.ofReal (c₁ * |Real.log epsilon| ^ K₁) *
            ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n *
              (c₁ * |Real.log epsilon| ^ K₁ * epsilon ^ upsilon d) ^ ledger.count n))
    (terminalBound : ENNReal.ofReal (prefixGainWeightB output leaf
          (normalThreeSelectCore output leaf) ((refinePlanB (normalThreeSelectCore output leaf)
            (outputMolecule output.word leaf)).length - 1) * emptyGainWeightCore output leaf) * t ≤
      ENNReal.ofReal ((c₁ * |Real.log epsilon| ^ K₁) ^
        (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
      ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
          ((refinePlanB (normalThreeSelectCore output leaf)
            (outputMolecule output.word leaf)).length - 1) *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e))
    (count954 : Eq954LeafCountBoundCore C954 output leaf)
    (rhoPositive : 1 ≤ source.definition71Rho)
    (linesBound : source.molecule.data.incidence.lineCount ≤
      2 * source.molecule.data.incidence.atomCount +
        GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) :
    ENNReal.ofReal (source.gain.factor d epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost j) * t ≤
    ENNReal.ofReal (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
      |Real.log epsilon| ^ (((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
        ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) *
      epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
          (ledger.unpaid.card : ℝ)) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))) := by
  set N := (refinePlanB (normalThreeSelectCore output leaf) (outputMolecule output.word leaf)).length - 1 with NDef
  set L := |Real.log epsilon| with LDef
  set υe := epsilon ^ upsilon d with υeDef
  set a := c₁ * L ^ K₁ with aDef
  set u := a * υe with uDef
  set ee := GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence with eeDef
  set R := ledger.relocated.card with RDef
  set U := ledger.unpaid.card with UDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have aOne : 1 ≤ a :=
    one_le_mul_of_one_le_of_one_le one_le_c₁ (Real.one_le_rpow logOne K₁Nonnegative)
  have aPositive : 0 < a := zero_lt_one.trans_le aOne
  have υePositive : 0 < υe := Real.rpow_pos_of_pos positive _
  have uPositive : 0 < u := mul_pos aPositive υePositive
  have μne : ∀ n, ENNReal.ofReal (u ^ ledger.count n) ≠ 0 := fun n =>
    (ENNReal.ofReal_pos.mpr (pow_pos uPositive _)).ne'
  have squareEq : c₁ ^ 2 * L ^ (2 * K₁) = a ^ 2 := by
    have power : L ^ (2 * K₁) = (L ^ K₁) ^ 2 := by
      rw [← Real.rpow_mul_natCast LPositive.le]
      congr 1
      push_cast
      ring
    rw [power, aDef, mul_pow]
  have aLeSq : a ≤ a ^ 2 := by nlinarith
  -- The unit nodes of the virtual costs.
  have unit' : ∀ n < N, ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
      cost n / ENNReal.ofReal (u ^ ledger.count n) ≤ 1 := by
    intro n below notLoss
    rw [ENNReal.div_le_iff (μne n) ENNReal.ofReal_ne_top, one_mul]
    exact unitNodes n below notLoss
  -- The loss nodes of the virtual costs, at `c₁²`, `2 K₁`.
  have loss' : ∀ n < N, PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
      ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) n) *
          (cost n / ENNReal.ofReal (u ^ ledger.count n)) ≤
        ENNReal.ofReal (c₁ ^ 2 * L ^ (2 * K₁)) *
          ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n) := by
    intro n below loss
    have bound := lossNodes n below loss
    have fNonnegative := prefixBlockFactorB_nonneg output leaf (normalThreeSelectCore output leaf) positive n
    rw [← mul_div_assoc, ENNReal.div_le_iff (μne n) ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) n) * cost n
        ≤ ENNReal.ofReal a * ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n *
            u ^ ledger.count n) := bound
      _ = ENNReal.ofReal a * ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n) *
            ENNReal.ofReal (u ^ ledger.count n) := by
          rw [ENNReal.ofReal_mul fNonnegative, mul_assoc]
      _ ≤ ENNReal.ofReal (c₁ ^ 2 * L ^ (2 * K₁)) *
            ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) n) *
            ENNReal.ofReal (u ^ ledger.count n) := by
          rw [squareEq]
          exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal aLeSq) le_rfl) le_rfl
  -- The terminal of the virtual costs: the relocated gains and logarithms are paid here.
  have fN := prefixBlockFactorB_nonneg output leaf (normalThreeSelectCore output leaf) positive N
  have relievedNonnegative : 0 ≤ ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
      ledger.relievedFactor e :=
    Finset.prod_nonneg fun e _ => ledger.relievedFactor_nonneg positive e
  have cardR : R ≤ ee := ledger.card_relocated_le
  have prodEq := ledger.prod_emptyEndFactorCore_eq
  have terminal' : ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) N *
        emptyGainWeightCore output leaf) * (t * ENNReal.ofReal (u ^ R * υe ^ U)) ≤
      ENNReal.ofReal ((c₁ ^ 2 * L ^ (2 * K₁)) ^ (1 + ee)) *
        ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
          ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
            emptyEndFactorCore output leaf e) := by
    calc ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) N *
          emptyGainWeightCore output leaf) * (t * ENNReal.ofReal (u ^ R * υe ^ U))
        = (ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf) N *
            emptyGainWeightCore output leaf) * t) * ENNReal.ofReal (u ^ R * υe ^ U) := by
          rw [mul_assoc]
      _ ≤ (ENNReal.ofReal (a ^ (1 + ee)) * ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
            ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e)) *
            ENNReal.ofReal (u ^ R * υe ^ U) := mul_le_mul' terminalBound le_rfl
      _ = ENNReal.ofReal (a ^ (1 + ee) * (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
            ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e) *
            (u ^ R * υe ^ U)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg aPositive.le _)
              (mul_nonneg fN relievedNonnegative)),
            ENNReal.ofReal_mul (pow_nonneg aPositive.le _)]
      _ ≤ ENNReal.ofReal ((a ^ 2) ^ (1 + ee) * (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
            ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
              emptyEndFactorCore output leaf e)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [prodEq]
          have powers : a ^ (1 + ee) * a ^ R ≤ (a ^ 2) ^ (1 + ee) := by
            rw [← pow_add, ← pow_mul]
            exact pow_le_pow_right₀ aOne (by omega)
          have rest : 0 ≤ prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
              ((∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e) *
                υe ^ (R + U)) :=
            mul_nonneg fN (mul_nonneg relievedNonnegative (pow_nonneg υePositive.le _))
          calc a ^ (1 + ee) * (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, ledger.relievedFactor e) *
                (u ^ R * υe ^ U)
              = (a ^ (1 + ee) * a ^ R) * (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
                  ((∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                    ledger.relievedFactor e) * υe ^ (R + U))) := by
                rw [uDef, mul_pow, pow_add]
                ring
            _ ≤ (a ^ 2) ^ (1 + ee) * (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
                  ((∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                    ledger.relievedFactor e) * υe ^ (R + U))) :=
                mul_le_mul_of_nonneg_right powers rest
      _ = ENNReal.ofReal ((c₁ ^ 2 * L ^ (2 * K₁)) ^ (1 + ee)) *
            ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf) N *
              ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                emptyEndFactorCore output leaf e) := by
          rw [squareEq, ENNReal.ofReal_mul (pow_nonneg (sq_nonneg a) _)]
  -- The original Step 3 on the virtual costs.
  have original := sector_constant_le_nineEightyOneB output leaf positive small logOne Bq
    BqNonnegative (c₁ ^ 2) (2 * K₁) (one_le_pow₀ one_le_c₁) (by linarith) logLarge BqLog C954
    (fun n => cost n / ENNReal.ofReal (u ^ ledger.count n)) (t * ENNReal.ofReal (u ^ R * υe ^ U))
    unit' loss' terminal' count954 rhoPositive linesBound
  -- The virtual node product times the relocated gains is the node product.
  have virtual := prod_div_mul_ofReal_prod N cost (fun n => u ^ ledger.count n)
    (fun n => pow_pos uPositive _)
  have prodPow : ∏ j ∈ Finset.range N, u ^ ledger.count j = u ^ R := by
    rw [Finset.prod_pow_eq_pow_sum, ledger.sum_count]
  rw [prodPow] at virtual
  have rewriteLeft : ENNReal.ofReal (source.gain.factor d epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range N, cost j / ENNReal.ofReal (u ^ ledger.count j)) *
      (t * ENNReal.ofReal (u ^ R * υe ^ U)) =
      ENNReal.ofReal (source.gain.factor d epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range N, cost j) * t * ENNReal.ofReal (υe ^ U) := by
    rw [← virtual, ENNReal.ofReal_mul (pow_nonneg uPositive.le _)]
    ring
  have positiveFactor : ENNReal.ofReal (υe ^ U) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos υePositive _)).ne'
  have XNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
      L ^ (((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
        ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) :=
    mul_nonneg (pow_nonneg (pow_nonneg (by linarith) 2) _) (Real.rpow_nonneg LPositive.le _)
  have powerSplit : epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) =
      epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) - (U : ℝ)) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) * υe ^ U := by
    rw [υeDef, ← Real.rpow_mul_natCast positive.le, ← Real.rpow_add positive]
    congr 1
    ring
  have rightSplit : ENNReal.ofReal (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
      L ^ (((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
        ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) *
      epsilon ^ (upsilon d * (goodCount input output.word leaf : ℝ) -
        ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))) =
      ENNReal.ofReal (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
        L ^ (((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) *
          ((goodCount input output.word leaf : ℝ) + (source.definition71Rho : ℝ))) *
        epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) - (U : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))) * ENNReal.ofReal (υe ^ U) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg XNonnegative (Real.rpow_nonneg positive.le _))]
    congr 1
    rw [powerSplit]
    ring
  rw [rewriteLeft, rightSplit] at original
  exact (ENNReal.mul_le_mul_iff_left positiveFactor ENNReal.ofReal_ne_top).mp original

/-- **The empty ledger gives back E5's Step 3**: with nothing relocated and
nothing unpaid the hypotheses are those of `sector_constant_le_nineEightyOneB`. -/
theorem sector_constant_le_nineEightyOneB_of_empty_ledger
    (output : PerLeafCore constants input) (leaf : Leaf output.word) (n : ℕ) :
    (EmptyEndLedgerB.empty output leaf (normalThreeSelectCore output leaf)).count n = 0 ∧
      ∀ e, (EmptyEndLedgerB.empty output leaf (normalThreeSelectCore output leaf)).relievedFactor e =
        emptyEndFactorCore output leaf e :=
  ⟨EmptyEndLedgerB.empty_count output leaf _ n, EmptyEndLedgerB.empty_relievedFactor output leaf _⟩

end LedgerStep

/-! ## The per-leaf (9.81) assembly from any sector constant -/

section PerLeaf

variable {d : ℕ}

/-- **The logarithmic exponent of the per-leaf (9.81) bound for a sector-constant
exponent `Ks`**: the clock exponent on `ρ + |A|`, `Ks`, and the end-radius
exponent on the unselected terminals. `nineEightyOneLogExponent` is the case
`Ks = (K₁ + 1)(2 C954 + 1) + C954`. -/
def ledgerLogExponentB (d layers C954 : ℕ) (Cv Ks : ℝ) : ℝ :=
  clockLogExponent d layers Cv * (1 + 3 * (C954 : ℝ)) + Ks +
    3 * (1 + 8 * (d : ℝ) * max 0 Cv) * (C954 : ℝ)

theorem nineEightyOneLogExponent_eq_ledgerB (d layers C954 : ℕ) (Cv K₁ : ℝ) :
    nineEightyOneLogExponent d layers C954 Cv K₁ =
      ledgerLogExponentB d layers C954 Cv ((K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ)) :=
  rfl

/-- **The per-leaf (9.81) assembly from a sector bound and a sector-constant
bound** (the proof of `exists_actual_word_981_capped_per_leaf_weightedB` with
its Step 3 factored out): per leaf a link set `A leaf` and a constant
`Csec leaf` bounding the word pairing of the link-weighted Gaussian test, with
`Csec leaf ≤ ((Bq+1)^2)^m |log ε|^(Ks(#good+ρ)) ε^(ex leaf)`; then the
normalized original integral of the radius-and-cap restricted covered payload is
at most the sum over the leaves of
`|log ε|^(ledgerLogExponentB … Ks (ρ + #good)) ε^(ex leaf) (C Δ)^m ∏ X_e^d`. -/
theorem exists_actual_word_981_capped_per_leaf_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (_before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Ks : ℝ) (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞) (ex : Leaf output.word → ℝ),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d),
            wordPairingB output leaf (normalThreeSelectCore output leaf) noTwo choices schedule
                input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (normalThreeSelectCore output leaf) noTwo choices
                  orientations theta beta Bq alpha Cv obs) ≤ Csec leaf) →
          (∀ leaf : Leaf output.word, Csec leaf ≤ ENNReal.ofReal
            (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ (Ks * ((goodCount input output.word leaf : ℝ) +
                (source.definition71Rho : ℝ))) * p.epsilon ^ ex leaf)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (ledgerLogExponentB d layers C954 Cv Ks *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ ex leaf *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, assembly⟩ :=
    Section92ActualLinkWeighted975AssemblyB.exists_actual_word_975_capped_assembly_of_weighted_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound Ks A Csec ex sectors sectorConstant count954 sourceCount terminalCount
    sourceSchedule X one
  have finiteSec : ∀ leaf, Csec leaf ≠ ⊤ := fun leaf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sectorConstant leaf)
  have bound := perOutput output (normalThreeSelectCore output) noTwo separated tau_same q ell
    before highest T horizon Bq BqNonnegative solutionBound A Csec finiteSec sectors sourceSchedule
    X one
  refine bound.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  -- The per-leaf term.
  set L := |Real.log p.epsilon| with LDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set e := ex leaf with eDef
  set spine := (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2
    with spineDef
  set omitted := (Finset.univ : Finset source.molecule.data.incidence.Atom) \
    Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
      (normalThreeSelectCore output leaf) noTwo with omittedDef
  set u := (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card
    with uDef
  set P := ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d with PDef
  set σ' := max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal with σDef
  set KB := clockLogExponent d layers Cv with KBDef
  set a := 1 + 8 * (d : ℝ) * max 0 Cv with aDef
  set cc := clockConstant Gamma gamma with ccDef
  set c₃ := (6 * Real.exp (2 * Real.pi)) ^ (5 * d) with c₃Def
  set Δ := (Delta.1 : ℝ) with ΔDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have ΔNonnegative : 0 ≤ Δ := NNReal.coe_nonneg _
  have ccNonnegative : 0 ≤ cc := clockConstant_nonneg Gamma gamma
  have KBNonnegative : 0 ≤ KB := clockLogExponent_nonneg d layers Cv
  have aNonnegative : 0 ≤ a := by
    have : 0 ≤ max 0 Cv := le_max_left 0 Cv
    have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have σOne : 1 ≤ σ' := le_max_left _ _
  have c₃Nonnegative : 0 ≤ c₃ := pow_nonneg (by positivity) _
  have PNonnegative : 0 ≤ P :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  have epsilonPowerNonnegative : 0 ≤ p.epsilon ^ e := Real.rpow_nonneg epsilonPositive.le e
  have AbNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m := pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The clock payment of Proposition 9.8.
  have tauLe : input.tau.1 ≤ Delta.1 := by rw [tau_same]; exact tauRange
  have clock := clocks input.tau tauLe omitted
  -- The collision sphere mass of the selected terminals.
  have selectedCard :
      (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤ m := by
    rw [Section92ActualSelectedAtomsB.card_selectedTerminalComponentsB,
      ← Section92ActualSelectedAtomsB.card_selectedAtomsB]
    have mapped : (Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
        (normalThreeSelectCore output leaf) noTwo).card =
        (Section92ActualSelectedAtomsB.selectedAtomsB spine).card := Finset.card_map _
    rw [← mapped]
    calc
      _ ≤ (Finset.univ : Finset source.molecule.data.incidence.Atom).card := Finset.card_le_univ _
      _ = m := by simp [mDef]
  have sphere : (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      spine) => HardSphere.collisionSphereMeasure d)) Set.univ ≤ ENNReal.ofReal (σ' ^ m) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have sphereLe : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal σ' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (HardSphere.collisionSphereMeasure d) Set.univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have oneLe : 1 ≤ ENNReal.ofReal σ' := ENNReal.one_le_ofReal.mpr σOne
    calc
      HardSphere.collisionSphereMeasure d Set.univ ^
          (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤
          ENNReal.ofReal σ' ^
            (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card :=
        pow_le_pow_left₀ zero_le sphereLe _
      _ ≤ ENNReal.ofReal σ' ^ m := pow_le_pow_right₀ oneLe selectedCard
      _ = ENNReal.ofReal (σ' ^ m) := (ENNReal.ofReal_pow (zero_le_one.trans σOne) m).symm
  -- The (9.54) counts of the clock and end-radius exponents.
  have counts := count954 leaf
  have omittedCount : (omitted.card : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : omitted.card ≤ 3 * C954 * (g + ρ) := by
      have bound := sourceCount leaf
      have head := counts.notNormalThree_le
      have deleted := counts.deleted_le
      calc
        omitted.card ≤ 2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf :=
          bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) deleted
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have terminalCountReal : (u : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : u ≤ 3 * C954 * (g + ρ) := by
      have bound := terminalCount leaf
      have head := counts.notNormalThree_le
      have empty := counts.emptyEnd_le
      calc
        u ≤ 2 * notNormalThreeCountCore output leaf +
            GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) empty
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have exponentBound : KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
      a * (u : ℝ) ≤ ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
    have gNonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h1 : KB * (omitted.card : ℝ) ≤ KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left omittedCount KBNonnegative
    have h2 : a * (u : ℝ) ≤ a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left terminalCountReal aNonnegative
    have h3 : KB * (ρ : ℝ) ≤ KB * ((g : ℝ) + (ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) KBNonnegative
    calc
      KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) =
          KB * (ρ : ℝ) + KB * (omitted.card : ℝ) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) := by
        ring
      _ ≤ KB * ((g : ℝ) + (ρ : ℝ)) + KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) +
          Ks * ((g : ℝ) + (ρ : ℝ)) + a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        linarith
      _ = ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
        simp only [ledgerLogExponentB, ← KBDef, ← aDef]
        ring
  -- Assembly of the four factors.
  have clockNonnegative : 0 ≤ (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
      (Real.rpow_nonneg LPositive.le _)
  have sectorNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e :=
    mul_nonneg (mul_nonneg AbNonnegative (Real.rpow_nonneg LPositive.le _))
      epsilonPowerNonnegative
  have radiusNonnegative : 0 ≤ c₃ ^ m * L ^ (a * (u : ℝ)) * P :=
    mul_nonneg (mul_nonneg (pow_nonneg c₃Nonnegative m) (Real.rpow_nonneg LPositive.le _))
      PNonnegative
  have sectorLe : Csec leaf ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) := by
    exact sectorConstant leaf
  calc
    ENNReal.ofReal B * Csec leaf * ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau omitted) *
        (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
          HardSphere.collisionSphereMeasure d)) Set.univ =
        (ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau omitted)) * Csec leaf *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
          (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
            HardSphere.collisionSphereMeasure d)) Set.univ := by
      ring
    _ ≤ ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)))) *
          ENNReal.ofReal (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * ENNReal.ofReal (σ' ^ m) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' clock sectorLe) le_rfl) sphere
    _ = ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
          (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg clockNonnegative sectorNonnegative)
          radiusNonnegative),
        ENNReal.ofReal_mul (mul_nonneg clockNonnegative sectorNonnegative),
        ENNReal.ofReal_mul clockNonnegative]
    _ ≤ ENNReal.ofReal (L ^ (ledgerLogExponentB d layers C954 Cv Ks *
          ((ρ : ℝ) + (g : ℝ))) * p.epsilon ^ e *
          (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P) := by
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) = L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * L ^ (a * (u : ℝ)) := by
        rw [Real.rpow_add LPositive, Real.rpow_add LPositive]
      have constantSplit : (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m =
          (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m := by
        simp only [nineEightyOneConstant, ← ccDef, ← c₃Def, ← σDef]
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      have monotone : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks *
            ((ρ : ℝ) + (g : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le logOne exponentBound
      have constantNonnegative : 0 ≤ (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
          AbNonnegative) (pow_nonneg c₃Nonnegative m)) (pow_nonneg (zero_le_one.trans σOne) m)
      calc
        (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
            (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m =
            L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
              a * (u : ℝ)) * p.epsilon ^ e *
              ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          rw [split]
          ring
        _ ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          apply mul_le_mul_of_nonneg_right _ PNonnegative
          apply mul_le_mul_of_nonneg_right _ constantNonnegative
          exact mul_le_mul_of_nonneg_right monotone epsilonPowerNonnegative
        _ = L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P := by
          rw [constantSplit]




/-- **The per-leaf (9.81) bound from multi-link weighted transfers and the
global ledger of the good empty ends.** The statement of
`exists_actual_word_981_capped_per_leaf_weightedB` with the node transfers of a
MULTI-link assignment `a leaf` and the node and terminal bounds of a ledger
`ledger leaf` (`sector_constant_le_nineEightyOneB_ledger`, at `c₁² ≤ |log ε|`):
every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - #unpaid) - (d-1)#bad) (C Δ)^m ∏ X_e^d`
with `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`. -/
theorem exists_actual_word_981_capped_per_leaf_ledgerB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d)
            (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
              (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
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
                        (ledger leaf).count n)) →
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
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((ledger leaf).unpaid.card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, generic⟩ := exists_actual_word_981_capped_per_leaf_of_sectorB
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallGeneric : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 :=
    smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, perOutput⟩ := generic p dimensionEq layersEq GammaEq smallGeneric two f0 finite
    source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount terminalCount
    rhoPositive linesBound sourceSchedule X one
  have sectors := fun leaf : Leaf output.word =>
    wordPairing_multiLink_weighted_le_terminal_costB p dimension two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo beta betaPositive.le gammaFold gammaFoldUpper q
      ell before highest Bq Cv (a leaf) (cost leaf) (transfer leaf) (t leaf) (terminal leaf)
  have constant := fun leaf : Leaf output.word =>
    sector_constant_le_nineEightyOneB_ledger output leaf (ledger leaf) epsilonPositive epsilonOne
      logOne Bq BqNonnegative c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 (cost leaf)
      (t leaf) (unitNodes leaf) (lossNodes leaf) (terminalBound leaf) (count954 leaf) rhoPositive
      (linesBound leaf)
  exact perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound ((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ))
    (fun leaf => (a leaf).links)
    (fun leaf => ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost leaf j) * t leaf)
    (fun leaf => upsilon d * ((goodCount input output.word leaf : ℝ) -
        ((ledger leaf).unpaid.card : ℝ)) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))
    sectors constant count954 sourceCount terminalCount sourceSchedule X one

end PerLeaf

/-! ## The ledger input of the final Section 9.2 assembly -/

section Inputs

open Section92ActualNinePointTwoAssembly Section92ActualLeafCountsB
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The ledger input: multi-link weighted node and terminal transfers with the
bounds of the global ledger** (the ledger form of
`WeightedNodeTerminalTransfersInput`), with NO unpaid good empty end: per leaf a
multi-link assignment, a ledger, one node cost function and one terminal cost,
the node transfers, the terminal transfer, and the unit-node, loss-node and
terminal bounds of `sector_constant_le_nineEightyOneB_ledger`. -/
def LedgerWeightedNodeTerminalTransfersInput (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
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
          ThirtyThreeBSeparatedOnRestrictionCore output →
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
          (∀ leaf : Leaf output.word, (ledger leaf).unpaid = ∅) ∧
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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
              (normalThreeSelectCore output leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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

/-- **The capped (9.81) per-leaf bound from the ledger input** (the proof of
`cappedLeafSumInput_of_weightedTransfers` with
`exists_actual_word_981_capped_per_leaf_ledgerB`): `K₀ =
nineEightyOneLogExponent d L C954 Cv (2 K₁)`, the threshold also containing
`e^{-c₁²}`. -/
theorem cappedLeafSumInput_of_ledgerTransfers (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : LedgerWeightedNodeTerminalTransfersInput d Gamma hd) :
    CappedLeafSumInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d Gamma gamma Bq,
    nineEightyOneConstant_pos d Gamma gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv (2 * K₁),
    nineEightyOneLogExponent_nonneg d layers C954 (by linarith), ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ := exists_actual_word_981_capped_per_leaf_ledgerB
    layers Gamma Delta Cv beta gamma hd betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-(c₁ ^ 2))) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule X one
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-(c₁ ^ 2)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ^ 2 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by positivity) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, links, ledger, cost, t, nothingUnpaid, transfer, terminal,
    unitNodes, lossNodes, terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT
      logSmall tauRange two f0 finite source constants input capLayer member tau_same density_same
      rhoOne output noTwo separated q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  refine (perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative
    logLarge BqLog links ledger cost t transfer terminal unitNodes lossNodes terminalBound count954
    (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf) schedule X one).trans_eq ?_
  refine Finset.sum_congr rfl fun leaf _ => ?_
  rw [nothingUnpaid leaf, Finset.card_empty, Nat.cast_zero, sub_zero]

/-- **The ledger input generalizes the one-link input**: a one-link assignment
with the empty ledger (nothing relocated, nothing unpaid) satisfies the ledger
bounds with the same constants. -/
theorem ledgerTransfers_of_weightedTransfers (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : WeightedNodeTerminalTransfersInput d Gamma hd) :
    LedgerWeightedNodeTerminalTransfersInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative layers Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilon0, positive0, perSource⟩ := perWidth Delta DeltaSmall
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated q ell before highest
    T horizon solutionBound
  obtain ⟨gammaFold, gammaFoldUpper, a, cost, t, transfer, terminal, unitNodes, lossNodes,
    terminalBound⟩ := perSource p dimensionEq layersEq GammaEq small logSmall tauRange two f0
      finite source constants input capLayer member tau_same density_same rhoOne output noTwo
      separated q ell before highest T horizon solutionBound
  refine ⟨gammaFold, gammaFoldUpper, fun leaf => (a leaf).toMultiB,
    fun leaf => EmptyEndLedgerB.empty output leaf (normalThreeSelectCore output leaf), cost, t,
    fun _ => rfl, transfer, terminal, ?_, ?_, ?_⟩
  · intro leaf n below notLoss
    rw [EmptyEndLedgerB.empty_count, pow_zero, ENNReal.ofReal_one]
    exact unitNodes leaf n below notLoss
  · intro leaf n below loss
    rw [EmptyEndLedgerB.empty_count, pow_zero, mul_one]
    exact lossNodes leaf n below loss
  · intro leaf
    simp only [EmptyEndLedgerB.empty_relievedFactor]
    exact terminalBound leaf

end Inputs

end

end Boltzmann.Estimates.Section92ActualLinkEmptyLedgerB
