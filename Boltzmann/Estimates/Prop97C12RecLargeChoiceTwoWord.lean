module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoSupport
public import Boltzmann.Estimates.Prop97LargeRootSplitChart
public import Boltzmann.Molecule.Section14RecordedOperation
public import Boltzmann.Molecule.Cutting.UpRunSequence
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# The Choice 2 word on a deletion target (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.11 (printed pp. 140-141),
Case A: "Then, to cut `X` into elementary molecules, we argue as Choice 2 in
the proof of Proposition 12.5 [...] each cyclic cluster provides one good
molecule"; Proposition 12.2(4) ("possibly after splitting into 2 sub-cases"),
Definition 8.10 (deletions precede cuttings; splittings at any stage) and
Definition 9.4 with the author's initial-gain correction.

A complete chain on the target `N` of an actual deletion prefix (all atoms to
none; its certified blocks from Choice 2 and any further plain blocks, e.g.
`Chain.ofRun`) is installed as the single tree of a legal word with that
prefix (`chainWord`): one printed near/far dichotomy per certified block, read
through the full chart of `N` (`largeRootSplitTree`), followed by the recorded
cuts of the concatenated run.  Its target and prefix are those of the
recollision-large frame word.  On every leaf of this word, for every qualified
source input with that epsilon:

* the leaf is legal and its output is the recorded pieces of the chain
  (`chainWord_run`);
* the leaf restriction lies in one printed sub-case of every certified block
  (`chainWord_cases`);
* if the chain was built on a support containing the physical support of the
  prefix, at least `|Q|` positions of the output are good for the corrected
  Definition 9.4 with the leaf's own inherited gain and goodness context
  (`chainWord_goodComponentCount`; old goodness at the same position and the
  same earlier prefix);
* its `{4}` count is the chain's (`chainWord_fourCount`, `chainWord_badCount`),
  every component is classified (`chainWord_classified`) and none is a
  `{33B}` (`chainWord_noThirtyThreeB`);
* the number of leaves is `2 ^ |Q|` (`chainWord_card_leaf`), at most `2` to the
  number of atoms of `N` (`chainWord_card_leaf_le`).

The once-only gain ledger follows from `gainPaidOnce_of_legal` and
`chainWord_run`.

Nonclaims: no Case A complement, no `ρ`, constant, threshold, leaf-count
bound or (9.51) estimate, and no `Output` is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section

namespace C12ChoiceTwo

/-! ## Chains: recorded steps, pairs, plain runs and the tree -/

namespace Chain

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}

/-- The recorded steps of all blocks of a chain, in their order. -/
def steps {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) :
    List (Finset data.incidence.Atom × Finset data.incidence.Atom) :=
  (C.blocks.map fun B => B.steps).flatten

/-- The near/far pairs of the certified blocks. -/
def pairList {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) :
    List (data.incidence.Edge × data.incidence.Edge) :=
  (Finset.univ : Finset C.Q).toList.map C.pairs

theorem pairList_length {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) :
    C.pairList.length = Fintype.card C.Q := by
  simp only [pairList, List.length_map, Finset.length_toList, Finset.card_univ]

theorem pair_mem_pairList {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T)
    (q : C.Q) : C.pairs q ∈ C.pairList :=
  List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- Every recorded step of a chain cuts a `{2}`, `{3}`, `{4}` or `{33A}` piece. -/
theorem steps_shape {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) :
    ∀ entry ∈ C.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
  intro entry member
  obtain ⟨l, lMem, entryMem⟩ := List.mem_flatten.mp member
  obtain ⟨R, rMem, rfl⟩ := List.mem_map.mp lMem
  exact C.shapes R rMem entry entryMem

/-- **The concatenated original run of a complete chain.** -/
theorem complete_run (C : Chain data epsilon support Finset.univ ∅) :
    ∃ R : data.incidence.proposition1217Run, R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = C.steps ∧ R.fourCount = C.fourTotal := by
  let blocks : Fin C.blocks.length → data.incidence.proposition1217Run := fun i => C.blocks.get i
  obtain ⟨R, rStart, rEnd, rSteps⟩ := data.incidence.section14_concat_rank_blocks C.blocks.length
    C.states blocks C.start C.finish
  have flat : (List.ofFn fun i => (blocks i).steps).flatten = (C.blocks.map fun B => B.steps).flatten := by
    congr 1
    exact List.ofFn_getElem_eq_map C.blocks (fun B => B.steps)
  refine ⟨R, rStart.trans C.states_zero, rEnd.trans C.states_length, rSteps.trans flat, ?_⟩
  unfold proposition1217Run.fourCount fourTotal
  rw [rSteps, flat, List.countP_flatten, List.map_map]
  rfl

/-- **A plain run as a chain**, with no certified block. -/
def ofRun (R : data.incidence.proposition1217Run)
    (shapes : ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2) :
    Chain data epsilon support R.start R.remaining where
  blocks := [R]
  states i := if i = 0 then R.start else R.remaining
  states_zero := ite_eq_left rfl
  states_length := ite_eq_right (by simp)
  start i := by
    obtain ⟨k, hk⟩ := i
    have zero : k = 0 := by simpa using hk
    subst zero
    exact (ite_eq_left rfl).symm
  finish i := by
    obtain ⟨k, hk⟩ := i
    have zero : k = 0 := by simpa using hk
    subst zero
    exact (ite_eq_right (by omega)).symm
  shapes B member := by
    rw [List.mem_singleton] at member
    subst member
    exact shapes
  Q := Empty
  index := ⟨fun q => q.elim, fun q => q.elim⟩
  pairs q := q.elim
  good q := q.elim

theorem fourTotal_ofRun (R : data.incidence.proposition1217Run)
    (shapes : ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2) :
    (ofRun (epsilon := epsilon) (support := support) R shapes).fourTotal = R.fourCount := by
  simp [fourTotal, ofRun]

theorem card_ofRun (R : data.incidence.proposition1217Run)
    (shapes : ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2) :
    Fintype.card (ofRun (epsilon := epsilon) (support := support) R shapes).Q = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun q => Empty.elim q⟩

/-- The tree of a chain read through a chart: one printed near/far dichotomy per
certified block, then the recorded cuts. -/
def wordTree {V : Type} (φ : V → Definition94Variables d data.incidence)
    {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T) :
    OperationTree data.incidence V :=
  largeRootSplitTree d data.incidence epsilon φ C.pairList
    (OperationTree.ofCuts data.incidence V (C.steps.map Prod.snd) 0)

/-- **The certified blocks of a chain stay good** on any restriction inside the
chain's support lying in one printed sub-case of each certified block, at
their own positions of the concatenated recorded pieces. -/
theorem recorded_goodCount {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T)
    (restriction : Set (Definition94Variables d data.incidence)) (links : InitialLinkData data.incidence)
    (layers : LayerData data.incidence) (inside : restriction ⊆ support)
    (cases : ∀ q : C.Q, ∃ j : Fin 2,
      restriction ⊆ nearFarCases d data.incidence epsilon (C.pairs q).1 (C.pairs q).2 j) :
    Fintype.card C.Q ≤ (GoodnessContext.mk epsilon restriction links layers).goodCount
      (data.incidence.section14RecordedPieces C.steps) := by
  let ctx : GoodnessContext d data.incidence := ⟨epsilon, restriction, links, layers⟩
  have blockGood (q : C.Q) : 1 ≤ ctx.goodCount
      (data.incidence.section14RecordedPieces (C.blocks.get (C.index q)).steps) := by
    obtain ⟨j, included⟩ := cases q
    exact (C.good q links layers j).trans (prop97_current_choice_two_goodCount_restrict epsilon
      (small := restriction)
      (large := support ∩ nearFarCases d data.incidence epsilon (C.pairs q).1 (C.pairs q).2 j)
      (fun _ member => ⟨inside member, included member⟩) links layers _)
  have count := prop97_current_choice_two_goodCount_indexed ctx
    (fun i => data.incidence.section14RecordedPieces (C.blocks.get i).steps) C.index blockGood
  have ofFn : (List.ofFn fun i => data.incidence.section14RecordedPieces (C.blocks.get i).steps) =
      C.blocks.map fun B => data.incidence.section14RecordedPieces B.steps :=
    List.ofFn_getElem_eq_map C.blocks (fun B => data.incidence.section14RecordedPieces B.steps)
  have pieces : (C.blocks.map fun B => data.incidence.section14RecordedPieces B.steps).flatten =
      data.incidence.section14RecordedPieces C.steps := by
    simp only [section14RecordedPieces, steps, List.map_flatten, List.map_map, Function.comp_def]
  rw [ofFn, pieces] at count
  exact count

/-- The certified blocks of a complete chain are at most as many as the atoms
(each has a good, hence nonempty, recorded piece). -/
theorem card_Q_le (C : Chain data epsilon support Finset.univ ∅) :
    Fintype.card C.Q ≤ (Finset.univ : Finset data.incidence.Atom).card := by
  have count := C.recorded_goodCount ∅ data.links data.layers (Set.empty_subset _)
    (fun _ => ⟨0, Set.empty_subset _⟩)
  have length : (GoodnessContext.mk (d := d) epsilon ∅ data.links data.layers).goodCount
      (data.incidence.section14RecordedPieces C.steps) ≤ C.steps.length := by
    unfold GoodnessContext.goodCount
    refine (List.length_filter_le _ _).trans ?_
    simp [section14RecordedPieces]
  obtain ⟨R, start, -, steps, -⟩ := C.complete_run
  have bound := q1217_steps_length_le R.steps R.start R.chain R.piece_subset
    (fun sa hsa => data.incidence.proposition1217_pieceIsElementary_nonempty (R.elementary sa hsa))
    R.head
  rw [steps, start] at bound
  exact count.trans (length.trans bound)

/-- The `{4}` components of the recorded pieces of a complete chain are its
`{4}` pieces. -/
theorem recorded_fourCount (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (C : Chain data epsilon support Finset.univ ∅) :
    GoodnessContext.fourCount (data.incidence.section14RecordedPieces C.steps) = C.fourTotal := by
  obtain ⟨R, -, -, steps, four⟩ := C.complete_run
  rw [← steps, ← four]
  unfold GoodnessContext.fourCount proposition1217Run.fourCount section14RecordedPieces
  rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro entry _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact CutComponent.piece_remainderOf_isFour_iff _ wf.linePathWellFormed wf.parentAcyclic regular _ _

/-- **Every branch of the tree of a complete chain** read through a full chart
is legal from the optional whole state and outputs the recorded pieces. -/
theorem wordTree_run {d : ℕ} {N : MoleculeData} {epsilon : ℝ}
    {support : Set (Definition94Variables d N.incidence)}
    (C : Chain N epsilon support Finset.univ ∅) (hfull : N.IsFull)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (b : OperationTree.Branch (C.wordTree
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull :
        Definition73RealAssociatedVariables d N.incidence → Definition94Variables d N.incidence))) :
    b.Legal (initialState (d := d) N) ∧
      (b.run (initialState (d := d) N)).molecule = N.incidence.section14RecordedPieces C.steps := by
  obtain ⟨R, start, finish, steps, -⟩ := C.complete_run
  obtain ⟨R', -, -, run, legal⟩ := largeRootSplitTree_branch d N.incidence epsilon
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull :
      Definition73RealAssociatedVariables d N.incidence → Definition94Variables d N.incidence)
    C.pairList (C.steps.map Prod.snd) b
    (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ)) Set.univ
  have cut := N.incidence.section14_recorded_complete_operation
    (Definition73RealAssociatedVariables d N.incidence) R (start.symm ▸ nonempty) finish R'
  dsimp only at cut
  rw [start, steps] at cut
  have optional : CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ) =
      [CutComponent.remainderOf N.incidence Finset.univ] :=
    CutMolecule.optional_of_ne _ nonempty.ne_empty
  rw [optional] at run legal
  have initial : initialState (d := d) N =
      ⟨[CutComponent.remainderOf N.incidence Finset.univ], Set.univ⟩ := by
    change (⟨CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ), Set.univ⟩ :
      OperationTree.State N.incidence (Definition73RealAssociatedVariables d N.incidence)) = _
    rw [optional]
  rw [initial]
  exact ⟨legal.mpr cut.1, congrArg OperationTree.State.molecule (run.trans cut.2)⟩

end Chain

/-- Old goodness at a position is corrected goodness at that position, for
every gain set. -/
theorem corrected_count_le {data : MoleculeData} (gain : InitialGainSet data) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    ctx.goodCount mol ≤ ((List.range mol.length).filter fun i =>
      ∃ X, mol[i]? = some X ∧ InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X).length := by
  unfold GoodnessContext.goodCount
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, position, good⟩ := counted
  exact ⟨X, position, InitialGainGoodness.Component.good_of_old _ _ good⟩

/-! ## Classification of the recorded shapes -/

-- Copied from `InitialGainGoodness.Component.largeRoot_classified_of_shape`.
/-- A `{2}`, `{3}`, `{4}` or `{33A}` component is good, normal or bad for the
corrected Definition 9.4, for every gain, context and earlier list. -/
theorem classified_of_shape {data : MoleculeData} (gain : InitialGainSet data) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) (earlier : data.incidence.CutMolecule)
    {X : data.incidence.CutComponent}
    (shape : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
  rcases shape with two | three | four | thirtyThree
  · exact Or.inr (Or.inl (Or.inl two))
  · by_cases good : InitialGainGoodness.Component.IsGoodThree gain ctx earlier X
    · rcases good with old | ⟨_, marked⟩
      · exact Or.inl (Or.inl (Or.inl old))
      · exact Or.inl (Or.inr ⟨Or.inl three, marked⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
  · exact Or.inr (Or.inr four)
  · by_cases good : ctx.IsGoodThirtyThreeA X
    · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨thirtyThree, good⟩)))

/-- A component with one atom is not a `{33B}`. -/
theorem not_thirtyThreeB_of_singleton {M : RawIncidence} {X : M.CutComponent} {a : M.Atom}
    (single : X.atoms = {a}) : ¬ X.IsThirtyThreeB := by
  rintro ⟨⟨m, n, distinct, pair, -⟩, -⟩
  have hm : m ∈ X.atoms := by rw [pair]; exact Finset.mem_insert_self _ _
  have hn : n ∈ X.atoms := by rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [single, Finset.mem_singleton] at hm hn
  exact distinct (hm.trans hn.symm)

/-- The recorded pieces of the steps of a chain have the four Choice 2 shapes. -/
theorem recorded_shape {data : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)}
    {S T : Finset data.incidence.Atom} (C : Chain data epsilon support S T)
    {i : ℕ} {X : data.incidence.CutComponent}
    (member : (data.incidence.section14RecordedPieces C.steps)[i]? = some X) :
    X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA := by
  unfold section14RecordedPieces at member
  rw [List.getElem?_map, Option.map_eq_some_iff] at member
  obtain ⟨entry, position, rfl⟩ := member
  have hpath := wf.linePathWellFormed
  have hacyclic := wf.parentAcyclic
  rcases C.steps_shape entry (List.mem_of_getElem? position) with two | three | four | pair
  · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff _ hpath hacyclic regular _ _).mpr two)
  · exact Or.inr (Or.inl
      ((CutComponent.piece_remainderOf_isThree_iff _ hpath hacyclic regular _ _).mpr three))
  · exact Or.inr (Or.inr (Or.inl
      ((CutComponent.piece_remainderOf_isFour_iff _ hpath hacyclic regular _ _).mpr four)))
  · exact Or.inr (Or.inr (Or.inr
      ((CutComponent.piece_remainderOf_isThirtyThreeA_iff _ hpath hacyclic regular _ _).mpr pair)))

/-! ## The word -/

section Word

variable {source : InitialGainMolecule} {N : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {support : Set (Definition94Variables d N.incidence)}

/-- The full chart of a full target. -/
abbrev fullChart (hfull : N.IsFull) :
    Definition73RealAssociatedVariables d N.incidence → Definition94Variables d N.incidence :=
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull

/-- **The Choice 2 word**: no original splitting, the actual deletion prefix to
`N` on the single original branch, and the tree of a complete chain read
through the full chart of `N`. -/
def chainWord (source : InitialGainMolecule) (trace : ODeletionPrefix source.molecule.data N)
    (hfull : N.IsFull) (C : Chain N epsilon support Finset.univ ∅) : Word source d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := N
  trace _ := trace
  tree _ := C.wordTree (fullChart hfull)
  tree_certified _ := by
    unfold Chain.wordTree
    exact largeRootSplitTree_splitCertified d _ epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable _ _
      (largeRoot_ofCuts_splitCertified _ _ _ 0)

/-- **Every leaf is legal and outputs the recorded pieces of the chain.** -/
theorem chainWord_run (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    leaf.2.Legal (initialState ((chainWord source trace hfull C).target leaf.1)) ∧
      outputMolecule (chainWord source trace hfull C) leaf =
        N.incidence.section14RecordedPieces C.steps :=
  C.wordTree_run hfull nonempty leaf.2

/-- **The leaf restriction lies in one printed sub-case of every certified
block.** -/
theorem chainWord_cases {family : Family} (input : QualifiedSourceInput source family d epsilon)
    (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅) (leaf : Leaf (chainWord source trace hfull C))
    (q : C.Q) : ∃ j : Fin 2,
      (goodnessContext input (chainWord source trace hfull C) leaf).restriction ⊆
        nearFarCases d N.incidence epsilon (C.pairs q).1 (C.pairs q).2 j := by
  obtain ⟨j, cells⟩ := largeRootSplitTree_cells d N.incidence epsilon (fullChart hfull) C.pairList
    (OperationTree.ofCuts N.incidence _ (C.steps.map Prod.snd) 0) leaf.2 (C.pairs q)
    (C.pair_mem_pairList q)
  refine ⟨j, ?_⟩
  rintro z ⟨current, ⟨original, ⟨_, inCell⟩, rfl⟩, rfl⟩
  exact cells inCell.2

/-- **Choice 2 good components on every leaf**, at their own positions of the
leaf's output, with the leaf's inherited gain and goodness context. -/
theorem chainWord_goodComponentCount {family : Family}
    (input : QualifiedSourceInput source family d epsilon)
    (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅)
    (covers : physicalSupport input trace ⊆ support)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    Fintype.card C.Q ≤ goodComponentCount input (chainWord source trace hfull C) leaf := by
  have run := chainWord_run trace hfull C nonempty leaf
  let ctx : GoodnessContext d N.incidence := goodnessContext input (chainWord source trace hfull C) leaf
  have count : Fintype.card C.Q ≤ ctx.goodCount (N.incidence.section14RecordedPieces C.steps) :=
    C.recorded_goodCount ctx.restriction N.links N.layers
      ((restriction_subset_physicalSupport input _ leaf).trans covers)
      (chainWord_cases input trace hfull C leaf)
  have same : ctx.goodCount (outputMolecule (chainWord source trace hfull C) leaf) =
      ctx.goodCount (N.incidence.section14RecordedPieces C.steps) := congrArg ctx.goodCount run.2
  unfold goodComponentCount
  exact count.trans (same.symm.le.trans
    (corrected_count_le (inheritedGain (chainWord source trace hfull C) leaf) ctx _))

/-- **The `{4}` pieces of every leaf are those of the chain.** -/
theorem chainWord_fourCount (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    GoodnessContext.fourCount (outputMolecule (chainWord source trace hfull C) leaf) =
      C.fourTotal := by
  have run := chainWord_run trace hfull C nonempty leaf
  have same : GoodnessContext.fourCount (M := N.incidence)
      (outputMolecule (chainWord source trace hfull C) leaf) =
      GoodnessContext.fourCount (N.incidence.section14RecordedPieces C.steps) :=
    congrArg (GoodnessContext.fourCount (M := N.incidence)) run.2
  exact same.trans (C.recorded_fourCount trace.target_wellFormed (N.incidence.isRegular_of_isFull hfull))

theorem chainWord_badCount (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    badCount (chainWord source trace hfull C) leaf =
      C.fourTotal + GoodnessContext.emptyEndCount N.incidence := by
  change GoodnessContext.fourCount (outputMolecule (chainWord source trace hfull C) leaf) +
    GoodnessContext.emptyEndCount N.incidence = _
  rw [chainWord_fourCount trace hfull C nonempty leaf]

/-- **Every component of every leaf is classified** (corrected Definition 9.4). -/
theorem chainWord_classified {family : Family} (input : QualifiedSourceInput source family d epsilon)
    (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    Classified input (chainWord source trace hfull C) leaf := by
  intro i X member
  obtain ⟨-, output⟩ := chainWord_run trace hfull C nonempty leaf
  rw [output] at member
  exact classified_of_shape _ _ _ (recorded_shape trace.target_wellFormed
    (N.incidence.isRegular_of_isFull hfull) C member)

/-- **No component of a leaf is a `{33B}`.** -/
theorem chainWord_noThirtyThreeB (trace : ODeletionPrefix source.molecule.data N)
    (hfull : N.IsFull) (C : Chain N epsilon support Finset.univ ∅)
    (nonempty : (Finset.univ : Finset N.incidence.Atom).Nonempty)
    (leaf : Leaf (chainWord source trace hfull C)) :
    ∀ (i : ℕ) (X : ((chainWord source trace hfull C).target leaf.1).incidence.CutComponent),
      (outputMolecule (chainWord source trace hfull C) leaf)[i]? = some X → ¬ X.IsThirtyThreeB := by
  intro i X member
  obtain ⟨-, output⟩ := chainWord_run trace hfull C nonempty leaf
  rw [output] at member
  rcases recorded_shape trace.target_wellFormed (N.incidence.isRegular_of_isFull hfull) C member with
    ⟨a, single, -⟩ | ⟨a, single, -⟩ | ⟨a, single, -⟩ | pair
  · exact not_thirtyThreeB_of_singleton single
  · exact not_thirtyThreeB_of_singleton single
  · exact not_thirtyThreeB_of_singleton single
  · exact fun thirtyThreeB => thirtyThreeB.2 pair

/-- **The leaves are `2 ^ |Q|` in number.** -/
theorem chainWord_card_leaf (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅) :
    Fintype.card (Leaf (chainWord source trace hfull C)) = 2 ^ Fintype.card C.Q := by
  rw [← C.pairList_length]
  have hconst : ∀ a : OperationTree.Branch (chainWord source trace hfull C).preSplit,
      Fintype.card (OperationTree.Branch ((chainWord source trace hfull C).tree a)) =
        2 ^ C.pairList.length :=
    fun _ => card_branch_largeRootSplitTree_ofCuts d _ epsilon _ C.pairList _
  have hone : Fintype.card
      (OperationTree.Branch (chainWord source trace hfull C).preSplit) = 1 :=
    OperationTree.P818.card_branch _
  rw [Fintype.card_sigma, Finset.sum_congr rfl (fun a _ => hconst a), Finset.sum_const,
    Finset.card_univ, hone, one_smul]

/-- The number of leaves is at most `2` to the number of atoms of the target. -/
theorem chainWord_card_leaf_le (trace : ODeletionPrefix source.molecule.data N) (hfull : N.IsFull)
    (C : Chain N epsilon support Finset.univ ∅) :
    Fintype.card (Leaf (chainWord source trace hfull C)) ≤
      2 ^ (Finset.univ : Finset N.incidence.Atom).card := by
  rw [chainWord_card_leaf]
  exact Nat.pow_le_pow_right (by norm_num) C.card_Q_le

end Word

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
