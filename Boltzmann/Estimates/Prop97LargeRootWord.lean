module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Estimates.Prop97InitialGainLeafLedger
public import Boltzmann.Estimates.Prop97LargeRootSplitChart
public import Boltzmann.Estimates.Prop97LargeRootGoods

/-!
# Proposition 12.3, large root: the legal operation word and its leaves

Locked source: arXiv:2408.07818v3, Proposition 12.3 and its proof (printed
pages 129–131: "we simply cut the whole molecule `M` using UP", with one
two-case splitting of Proposition 12.2(4) per component containing a cycle,
"the total number of sub-cases caused by this is bounded by `2^{|M|}`"),
Definition 8.10 (deletions precede cuttings; splittings at any stage),
Definition 9.4, Remark 8.17 (`z_{e′} = z_e` along a maximal ov-segment on the
support), Remark 10.2 (printed page 96) and the author's initial-gain
correction (`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md`).

The I2 carrier of `Prop97BlueprintInterface` (GAIN, read-only snapshot) asks
for a legal operation word on the source, cut on every leaf of a partition of
the whole original variable space. For the large root this word has no
deletion and no original splitting: its single original branch keeps the
source itself (`ODeletionPrefix.done`), and its tree is one printed near/far
dichotomy per cyclic component (read through the full all-edge chart, with
the printed `≤` / `>` sub-cases) followed by the cutting sequence of one
execution of UP cutting the cyclic components first.

Proved here, on every leaf:

* the leaf's branch is legal from the optional starting state, and the
  number of leaves is `2^{#cyclic components} ≤ 2^{|M|}`;
* the leaf's final molecule is the list of UP pieces, the inherited gain set
  is the source's own selected gain set, the original cell's stage reader is
  the identity, and the leaf's support restriction is constant along maximal
  ov-segments (from the regular-contact clause of the actual support) and lies
  in one printed sub-case of each dichotomy;
* `Classified` (every component good, normal or bad, corrected Definition 9.4)
  and the once-only gain ledger `GainPaidOnce`;
* for the regular corrected class: `badCount ≤ rootCard` and
  `rootCard ≤ 17·(goodCount + (rootCard − badCount))`;
* for the error class: `badCount ≤ rootCard`.

Structural premises: `NoTwoOvSegments` (Proposition 10.4(2)) for the
classification and the regular count, and `AtMostTwoLinksPerEnd`
(Proposition 10.4(8), a property of the Remark 10.2 replacement links) for the
regular count. No other premise beyond the actual source, its `SourceInput`
and the corrected class predicates is used.

Nonclaims: no `ρ`, constant, `ε` threshold or leaf-count numeric is used; this
is not `ActualLargeRootProducer` and not Proposition 9.7. The final wrapper
waits for the interface decision on the two structural premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97LargeRoot

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.HardSphere.Proposition97Blueprint

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The word -/

/-- An initial-gain set is determined by its selected bottom ends. -/
theorem largeRoot_initialGainSet_ext {data : MoleculeData} {g g' : InitialGainSet data}
    (h : g.ends = g'.ends) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

variable {source : InitialGainMolecule} {d : ℕ}

/-- The full chart of the source's real associated variables to all edges. -/
def largeRootChart (hfull : source.molecule.data.IsFull) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence →
      Definition94Variables d source.molecule.data.incidence :=
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull

theorem measurable_largeRootChart (hfull : source.molecule.data.IsFull) :
    Measurable (largeRootChart (d := d) hfull) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable

/-- One printed dichotomy per cyclic component, read through the full chart,
followed by the cutting sequence of the plan's execution of UP. -/
def largeRootTree (hfull : source.molecule.data.IsFull) (epsilon : ℝ)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  largeRootSplitTree d source.molecule.data.incidence epsilon (largeRootChart hfull) P.pairs
    (OperationTree.ofCuts source.molecule.data.incidence _
      (source.molecule.data.incidence.upRunCuts P.run.steps) 0)

/-- **The large-root legal operation word (Definition 8.10).** No original
splitting and no deletion: the single original branch keeps the source; its
tree is `largeRootTree`. -/
def largeRootWord (hfull : source.molecule.data.IsFull) (epsilon : ℝ)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed) :
    Word source d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := source.molecule.data
  trace _ := ODeletionPrefix.done source.molecule.data source.molecule.wellFormed
  tree _ := largeRootTree hfull epsilon P
  tree_certified _ :=
    largeRootSplitTree_splitCertified d _ epsilon (measurable_largeRootChart hfull) P.pairs _
      (largeRoot_ofCuts_splitCertified _ _ _ 0)

variable {epsilon : ℝ}

/-! ## The single original branch -/

/-- The deletion-free stage reader is the identity. -/
theorem largeRootWord_stageMap (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (β : OperationTree.Branch (largeRootWord (d := d) hfull epsilon P).preSplit)
    (hfull' : source.molecule.data.IsFull)
    (x : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    stageMap ((largeRootWord (d := d) hfull epsilon P).trace β) hfull' x = x := by
  show (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull').symm
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull' x) = x
  exact MeasurableEquiv.symm_apply_apply _ x

/-- No gain set is recomputed: the inherited gain set is the source's own. -/
theorem largeRootWord_inheritedGain (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    (inheritedGain (largeRootWord (d := d) hfull epsilon P) leaf :
      InitialGainSet source.molecule.data) = source.gain := by
  apply largeRoot_initialGainSet_ext
  ext x
  exact q1218_actual_initialGain_mem
    (ODeletionPrefix.done source.molecule.data source.molecule.wellFormed) source.gain x

/-- The leaf's final molecule is the list of the plan's UP pieces. -/
theorem largeRootWord_outputMolecule (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    outputMolecule (largeRootWord (d := d) hfull epsilon P) leaf =
      source.molecule.data.incidence.upRunPieces P.run.steps := by
  obtain ⟨β, b⟩ := leaf
  obtain ⟨R', -, -, hrun, -⟩ := largeRootSplitTree_branch d source.molecule.data.incidence epsilon
    (largeRootChart hfull) P.pairs (source.molecule.data.incidence.upRunCuts P.run.steps) b
    (CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence Finset.univ))
    Set.univ
  have hrunEq := P.run.run.run_ofCuts source.molecule.data.incidence
    (Definition73RealAssociatedVariables d source.molecule.data.incidence)
    source.molecule.data.incidence.toyUp_initial_invariant [] R'
  simp only [List.length_nil] at hrunEq
  have hfinal : CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence
      P.run.fin.remaining) = [] := CutMolecule.optional_of_eq _ P.run.fin_empty
  have h1 := congrArg OperationTree.State.molecule hrun
  have h2 := congrArg OperationTree.State.molecule hrunEq
  refine h1.trans (h2.trans ?_)
  simp [hfinal]

/-- **Every leaf is legal** from the optional starting state of the source. -/
theorem largeRootWord_legal (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    leaf.2.Legal (Proposition97Blueprint.initialState
      ((largeRootWord (d := d) hfull epsilon P).target leaf.1)) := by
  obtain ⟨β, b⟩ := leaf
  obtain ⟨R', -, -, -, hlegal⟩ := largeRootSplitTree_branch d source.molecule.data.incidence
    epsilon (largeRootChart hfull) P.pairs (source.molecule.data.incidence.upRunCuts P.run.steps)
    b (CutMolecule.optional (CutComponent.remainderOf source.molecule.data.incidence Finset.univ))
    Set.univ
  have hlegal' := P.run.run.legal_ofCuts source.molecule.data.incidence
    (Definition73RealAssociatedVariables d source.molecule.data.incidence)
    source.molecule.data.incidence.toyUp_initial_invariant [] R'
  simp only [List.length_nil] at hlegal'
  exact hlegal.mpr hlegal'

/-- The leaves are `2^{#cyclic components}` in number. -/
theorem largeRootWord_card_leaf (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed) :
    Fintype.card (Leaf (largeRootWord (d := d) hfull epsilon P)) = 2 ^ P.pairs.length := by
  have hconst : ∀ a : OperationTree.Branch (largeRootWord (d := d) hfull epsilon P).preSplit,
      Fintype.card (OperationTree.Branch ((largeRootWord (d := d) hfull epsilon P).tree a)) =
        2 ^ P.pairs.length :=
    fun _ => card_branch_largeRootSplitTree_ofCuts d _ epsilon _ P.pairs _
  have hone : Fintype.card
      (OperationTree.Branch (largeRootWord (d := d) hfull epsilon P).preSplit) = 1 :=
    OperationTree.P818.card_branch _
  rw [Fintype.card_sigma, Finset.sum_congr rfl (fun a _ => hconst a), Finset.sum_const,
    Finset.card_univ, hone, one_smul]

/-- The number of leaves is at most `2^{|M|}`. -/
theorem largeRootWord_card_leaf_le (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed) :
    Fintype.card (Leaf (largeRootWord (d := d) hfull epsilon P)) ≤
      2 ^ source.molecule.data.incidence.atomCount := by
  rw [largeRootWord_card_leaf]
  exact Nat.pow_le_pow_right (by norm_num)
    (source.molecule.data.largeRootPlan_pairs_length_le_atomCount P)

/-! ## The leaf's support restriction -/

/-- A point of the leaf's restriction is the chart image of a point of the
actual support in the leaf's cell. -/
theorem largeRootWord_mem_restriction (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P))
    {z : Definition94Variables d source.molecule.data.incidence}
    (hz : z ∈ (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf).restriction) :
    ∃ x, x ∈ input.support ∧ x ∈ OperationTree.P818.Branch.cells leaf.2 ∧
      z = largeRootChart input.full x := by
  obtain ⟨y, ⟨x, ⟨hxs, hxc⟩, rfl⟩, rfl⟩ := hz
  refine ⟨x, hxs, ?_, ?_⟩
  · have hcell := hxc.2
    rw [Set.mem_preimage, largeRootWord_stageMap] at hcell
    exact hcell
  · rw [largeRootWord_stageMap]
    rfl

/-- **Remark 8.17 on the leaf.** The regular-contact clause of the actual
support makes the leaf's restriction constant along maximal ov-segments. -/
theorem largeRootWord_segmentConstant (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    SegmentConstant source.molecule.data.incidence
      (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf).restriction := by
  intro z hz e f same
  obtain ⟨x, hxs, -, rfl⟩ := largeRootWord_mem_restriction input P leaf hz
  exact source.molecule.wellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    input.presentations epsilon _ hxs.2 same

/-- **Every listed dichotomy is decided on the leaf**, in its printed
sub-case. -/
theorem largeRootWord_decided (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    ∀ pr ∈ P.pairs,
      (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf).PositionsNear
          pr.1 pr.2 ∨
        (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf).PositionsFar
          pr.1 pr.2 := by
  intro pr hpr
  obtain ⟨j, hj⟩ := largeRootSplitTree_cells d source.molecule.data.incidence epsilon
    (largeRootChart input.full) P.pairs
    (OperationTree.ofCuts source.molecule.data.incidence _
      (source.molecule.data.incidence.upRunCuts P.run.steps) 0) leaf.2 pr hpr
  obtain ⟨j, bound⟩ := j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · left
    intro z hz
    obtain ⟨x, -, hxc, rfl⟩ := largeRootWord_mem_restriction input P leaf hz
    exact hj hxc
  · right
    intro z hz
    obtain ⟨x, -, hxc, rfl⟩ := largeRootWord_mem_restriction input P leaf hz
    exact le_of_lt (hj hxc)

/-! ## The counts of the I2 carrier on a leaf -/

theorem largeRootWord_goodComponentCount (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    goodComponentCount input (largeRootWord (d := d) input.full epsilon P) leaf =
      (source.molecule.data.largeRootGoodIndices source.gain
        (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf)
        (source.molecule.data.incidence.upRunPieces P.run.steps)).card := by
  classical
  unfold goodComponentCount
  rw [largeRootWord_outputMolecule, largeRootWord_inheritedGain]
  unfold MoleculeData.largeRootGoodIndices
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  congr 1
  exact List.filter_congr fun i _ => decide_eq_decide.mpr Iff.rfl

theorem largeRootWord_goodEmptyCount (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    goodEmptyCount input (largeRootWord (d := d) input.full epsilon P) leaf =
      (source.molecule.data.incidence.edgeFinset.filter
        (InitialGainGoodness.Component.IsGoodEmptyEnd source.gain
          (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf))).card := by
  unfold goodEmptyCount
  rw [largeRootWord_inheritedGain]
  rfl

theorem largeRootWord_badCount (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    badCount (largeRootWord (d := d) hfull epsilon P) leaf =
      GoodnessContext.fourCount (source.molecule.data.incidence.upRunPieces P.run.steps) +
        GoodnessContext.emptyEndCount source.molecule.data.incidence := by
  unfold badCount
  rw [largeRootWord_outputMolecule]
  rfl

/-- `rootCard` is `|H| = |r(M)|`. -/
theorem largeRoot_rootCard_eq (source : InitialGainMolecule) :
    rootCard source = source.molecule.data.layers.rootLineNumber := by
  unfold rootCard LayerData.rootLineNumber
  rw [source.molecule.data.layers.linesCrossingAt_top_eq_rootLines]

/-! ## The leaf properties -/

/-- **Classification on every leaf** (corrected Definition 9.4).
`NoTwoOvSegments` (Proposition 10.4(2)) is an explicit structural premise. -/
theorem largeRootWord_classified (input : SourceInput source d epsilon)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Classified input (largeRootWord (d := d) input.full epsilon P) leaf := by
  intro i X hX
  rw [largeRootWord_outputMolecule] at hX ⊢
  rw [largeRootWord_inheritedGain]
  exact InitialGainGoodness.Component.largeRoot_classified_upRunPieces
    source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
    (source.molecule.data.incidence.isRegular_of_isFull input.full)
    source.molecule.wellFormed.atomsHaveTwoTopPorts source.molecule.wellFormed.atomsHaveTwoBottomPorts
    noTwo (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
    P.run.run source.gain _ i X hX

/-- **The once-only gain ledger on every leaf**, from GAIN's
`gainPaidOnce_of_legal`. -/
theorem largeRootWord_gainPaidOnce (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    GainPaidOnce input (largeRootWord (d := d) input.full epsilon P) leaf :=
  gainPaidOnce_of_legal input _ leaf (largeRootWord_legal input.full P leaf)

/-- **Proposition 12.3 on every leaf, regular corrected class.**
`badCount ≤ rootCard` and `rootCard ≤ 17·(goodCount + (rootCard − badCount))`.
`NoTwoOvSegments` (Proposition 10.4(2)) and `AtMostTwoLinksPerEnd`
(Proposition 10.4(8)) are explicit structural premises; the corrected
Proposition 10.4(9), loop-free links, clause (1b), the lifespans and fullness
are read from the actual source and its input. -/
theorem largeRootWord_regular_count (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters) {d : ℕ} {epsilon : ℝ}
    (input : SourceInput source d epsilon)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (eight : source.molecule.data.AtMostTwoLinksPerEnd)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    badCount (largeRootWord (d := d) input.full epsilon P) leaf ≤ rootCard source ∧
      rootCard source ≤ 17 * (goodCount input (largeRootWord (d := d) input.full epsilon P) leaf +
        (rootCard source - badCount (largeRootWord (d := d) input.full epsilon P) leaf)) := by
  have hloop := source.molecule.data.largeRoot_linksLoopless_of_forest source.molecule.wellFormed
    member.2.2.2.2.2.1.2
  have h109g := source.largeRoot_nineTop_of_exactF member
  obtain ⟨h1, h2⟩ := source.molecule.data.largeRoot_count source.molecule.wellFormed
    member.2.2.2.2.1 member.2.2.1 input.full noTwo eight hloop source.gain h109g P
    (goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf) rfl
    (largeRootWord_segmentConstant input P leaf) (largeRootWord_decided input P leaf)
  rw [largeRootWord_badCount, largeRoot_rootCard_eq]
  unfold goodCount
  rw [largeRootWord_goodComponentCount, largeRootWord_goodEmptyCount]
  exact ⟨h1, h2⟩

/-- **Part 1 of Proposition 12.3 on every leaf, error class:**
`badCount ≤ rootCard`. It uses only clause (1b), the lifespans and fullness. -/
theorem largeRootWord_error_count (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFErrorRepresentative parameters) {d : ℕ} {epsilon : ℝ}
    (input : SourceInput source d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    badCount (largeRootWord (d := d) input.full epsilon P) leaf ≤ rootCard source := by
  rw [largeRootWord_badCount, largeRoot_rootCard_eq]
  exact source.molecule.data.largeRoot_four_add_emptyEnd_le source.molecule.wellFormed
    member.2.2.2.2.2.1 member.2.2.1 input.full P.run

end

end Boltzmann.HardSphere.Proposition97LargeRoot
