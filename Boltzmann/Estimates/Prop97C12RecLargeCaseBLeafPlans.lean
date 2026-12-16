module

public import Boltzmann.Estimates.Prop97C12RecLargeCaseBLeafScores
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoWord
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext

/-!
# The three kinds of new leaves of Case B (cc, P12.11)

Locked arXiv:2408.07818v3, proofs of Propositions 12.5 and 12.11 (printed
pp. 132-142).

On the leaf continuation word each old leaf gets one of three plans; this
file reads every new leaf of each kind:

* a leaf replaced by the tree of a complete Choice 2 chain read through the
  full chart (`c12_continuation_chain_leaf`): legal, gain paid once,
  classified, at least `|Q|` good positions and the chain's `{4}` count;
* a leaf replaced by a complete tally (`c12_continuation_tally_leaf`): legal,
  gain paid once, classified when the tally is classified in the old context,
  the old corrected good count of the tally and its `{4}` count;
* a continued leaf (`c12_continuation_continued_leaf`): legal, gain paid
  once, classified when the kept prefix is and the tail has the four tally
  shapes, the good positions of the kept prefix, and the `{4}` count of the
  prefix plus the tail.

Nonclaims: no choice of plan and no payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section

/-- The tree of a chain read through the full chart is split-certified. -/
theorem c12_chain_wordTree_certified {N : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d N.incidence)} (hfull : N.IsFull)
    (C : C12ChoiceTwo.Chain N epsilon support Finset.univ ∅) :
    SplitCertified (C.wordTree (C12ChoiceTwo.fullChart (d := d) hfull)) := by
  unfold C12ChoiceTwo.Chain.wordTree
  exact largeRootSplitTree_splitCertified d _ epsilon
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable _ _
    (largeRoot_ofCuts_splitCertified _ _ _ 0)

/-- The tree of a complete chain has at most `2` to the number of atoms cases. -/
theorem c12_chain_wordTree_subCases {N : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d N.incidence)} (hfull : N.IsFull)
    (C : C12ChoiceTwo.Chain N epsilon support Finset.univ ∅) :
    (C.wordTree (C12ChoiceTwo.fullChart (d := d) hfull)).subCases ≤
      2 ^ (Finset.univ : Finset N.incidence.Atom).card := by
  unfold C12ChoiceTwo.Chain.wordTree
  rw [largeRootSplitTree_subCases, OperationTree.subCases_eq_one_of_isCuttingSequence _
    (OperationTree.ofCuts_isCuttingSequence _ _ _ 0), mul_one, C.pairList_length]
  exact Nat.pow_le_pow_right (by norm_num) C.card_Q_le

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- **A leaf replaced by the tree of a complete Choice 2 chain.** -/
theorem c12_continuation_chain_leaf
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) (old : Leaf word)
    (oldLeaf : c12LeafContinuationWordOldLeaf input word plans leaf = old)
    (C : C12ChoiceTwo.Chain (word.target old.1) epsilon
      (C12ChoiceTwo.physicalSupport input (word.trace old.1)) Finset.univ ∅)
    (nonempty : (Finset.univ : Finset (word.target old.1).incidence.Atom).Nonempty)
    (replaced : plans old = .replaceBy
      (C.wordTree (C12ChoiceTwo.fullChart ((word.trace old.1).target_isFull input.full)))
      (c12_chain_wordTree_certified ((word.trace old.1).target_isFull input.full) C)) :
    let next := c12LeafContinuationWord input word plans
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      Classified input next leaf ∧
      Fintype.card C.Q ≤ goodComponentCount input next leaf ∧
      GoodnessContext.fourCount (outputMolecule next leaf) = C.fourTotal := by
  intro next
  subst oldLeaf
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have hfull : (word.target old.1).IsFull := (word.trace old.1).target_isFull input.full
  have wf : (word.target old.1).WellFormed := (word.trace old.1).target_wellFormed
  have regular : (word.target old.1).incidence.IsRegular :=
    (word.target old.1).incidence.isRegular_of_isFull hfull
  obtain ⟨branch, outputSame, cellsSame, legalIff⟩ :=
    c12_leaf_continuation_word_replaced_branch input word plans leaf _ _ replaced
  obtain ⟨branchLegal, branchRun⟩ := C.wordTree_run hfull nonempty branch
  have legal : leaf.2.Legal (initialState (next.target leaf.1)) := legalIff.mpr branchLegal
  have output : outputMolecule next leaf =
      (word.target old.1).incidence.section14RecordedPieces C.steps :=
    outputSame.trans branchRun
  refine ⟨legal, gainPaidOnce_of_legal input next leaf legal, ?_, ?_, ?_⟩
  · intro i X member
    rw [output] at member
    exact C12ChoiceTwo.classified_of_shape _ _ _
      (C12ChoiceTwo.recorded_shape wf regular C member)
  · let ctx : GoodnessContext d (word.target old.1).incidence := goodnessContext input next leaf
    have cases : ∀ q : C.Q, ∃ j : Fin 2,
        ctx.restriction ⊆ nearFarCases d (word.target old.1).incidence epsilon
          (C.pairs q).1 (C.pairs q).2 j := by
      intro q
      obtain ⟨j, cells⟩ := largeRootSplitTree_cells d (word.target old.1).incidence epsilon
        (C12ChoiceTwo.fullChart (d := d) hfull) C.pairList
        (OperationTree.ofCuts (word.target old.1).incidence _ (C.steps.map Prod.snd) 0) branch
        (C.pairs q) (C.pair_mem_pairList q)
      refine ⟨j, ?_⟩
      rintro z ⟨current, ⟨original, ⟨_, inCell⟩, rfl⟩, rfl⟩
      have inLeaf : stageMap (word.trace old.1) input.full original ∈
          OperationTree.P818.Branch.cells leaf.2 := inCell.2
      rw [cellsSame] at inLeaf
      exact cells inLeaf
    have count : Fintype.card C.Q ≤
        ctx.goodCount ((word.target old.1).incidence.section14RecordedPieces C.steps) :=
      C.recorded_goodCount ctx.restriction (word.target old.1).links (word.target old.1).layers
        (C12ChoiceTwo.restriction_subset_physicalSupport input next leaf) cases
    have same : ctx.goodCount (outputMolecule next leaf) =
        ctx.goodCount ((word.target old.1).incidence.section14RecordedPieces C.steps) :=
      congrArg ctx.goodCount output
    unfold goodComponentCount
    exact count.trans (same.symm.le.trans
      (C12ChoiceTwo.corrected_count_le (inheritedGain next leaf) ctx _))
  · rw [output]
    exact C.recorded_fourCount wf regular

/-- **A leaf replaced by a complete tally** classified in the old context. -/
theorem c12_continuation_tally_leaf
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) (old : Leaf word)
    (oldLeaf : c12LeafContinuationWordOldLeaf input word plans leaf = old)
    (tally : (word.target old.1).incidence.proposition1217Tally)
    (replaced : plans old = .replaceBy
      (OperationTree.ofCuts _ _ (tally.steps.map Prod.snd) 0)
      (splitCertified_of_isCuttingSequence _
        (OperationTree.ofCuts_isCuttingSequence _ _ (tally.steps.map Prod.snd) 0)))
    (whole : tally.start = Finset.univ)
    (classified : ∀ i X, (q1217TallyComponents tally)[i]? = some X →
      InitialGainGoodness.Component.IsGood (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        InitialGainGoodness.Component.IsNormal (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        GoodnessContext.IsBad X) :
    let next := c12LeafContinuationWord input word plans
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      Classified input next leaf ∧
      (goodnessContext input word old).goodCount (q1217TallyComponents tally) ≤
        goodComponentCount input next leaf ∧
      GoodnessContext.fourCount (outputMolecule next leaf) = tally.fourCount := by
  intro next
  subst oldLeaf
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have hfull : (word.target old.1).IsFull := (word.trace old.1).target_isFull input.full
  have wf : (word.target old.1).WellFormed := (word.trace old.1).target_wellFormed
  have regular : (word.target old.1).incidence.IsRegular :=
    (word.target old.1).incidence.isRegular_of_isFull hfull
  obtain ⟨legal, paid, context, output⟩ :=
    c12_leaf_continuation_word_replaced_tally input word plans leaf tally replaced whole
  refine ⟨legal, paid, ?_, ?_, ?_⟩
  · intro i X member
    change (outputMolecule next leaf)[i]? = some X at member
    rw [output] at member
    change InitialGainGoodness.Component.IsGood (inheritedGain word old)
        (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
      InitialGainGoodness.Component.IsNormal (inheritedGain word old)
        (goodnessContext input next leaf) ((outputMolecule next leaf).take i) X ∨
      GoodnessContext.IsBad X
    rw [context, output]
    exact classified i X member
  · unfold goodComponentCount
    rw [output, context]
    exact C12ChoiceTwo.corrected_count_le (inheritedGain next leaf) _ _
  · rw [output]
    exact q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic regular tally

/-- **A continued leaf**: the kept prefix and a complement tally after it. -/
theorem c12_continuation_continued_leaf
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans)) (old : Leaf word)
    (oldLeaf : c12LeafContinuationWordOldLeaf input word plans leaf = old)
    (oldLegal : old.2.Legal (initialState (word.target old.1)))
    (prefix_ : (word.target old.1).incidence.CutMolecule)
    (S : Finset (word.target old.1).incidence.Atom)
    (oldOutput : outputMolecule word old = prefix_ ++
      CutMolecule.optional (CutComponent.remainderOf (word.target old.1).incidence S))
    (T : (word.target old.1).incidence.proposition1217Tally)
    (tailShapes : ∀ X ∈ q1217TallyComponents T,
      X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA)
    (tailLegal : (OperationTree.branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (T.steps.map Prod.snd) prefix_.length).Legal
        ⟨prefix_ ++ CutMolecule.optional
          (CutComponent.remainderOf (word.target old.1).incidence S), Set.univ⟩)
    (tailRun : (OperationTree.branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (T.steps.map Prod.snd) prefix_.length).run
        ⟨prefix_ ++ CutMolecule.optional
          (CutComponent.remainderOf (word.target old.1).incidence S), Set.univ⟩ =
      ⟨prefix_ ++ q1217TallyComponents T, Set.univ⟩)
    (continued : plans old = .continueWith (T.steps.map Prod.snd) prefix_.length)
    (positions : Finset ℕ)
    (good : ∀ i ∈ positions, i < prefix_.length ∧
      ∃ X, (outputMolecule word old)[i]? = some X ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word old)
          (goodnessContext input word old) ((outputMolecule word old).take i) X)
    (prefixClassified : ∀ i X, i < prefix_.length →
      (outputMolecule word old)[i]? = some X →
        InitialGainGoodness.Component.IsGood (inheritedGain word old)
            (goodnessContext input word old) ((outputMolecule word old).take i) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word old)
            (goodnessContext input word old) ((outputMolecule word old).take i) X ∨
          GoodnessContext.IsBad X) :
    let next := c12LeafContinuationWord input word plans
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      Classified input next leaf ∧
      positions.card ≤ goodComponentCount input next leaf ∧
      GoodnessContext.fourCount (outputMolecule next leaf) =
        GoodnessContext.fourCount prefix_ + T.fourCount := by
  intro next
  subst oldLeaf
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have hfull : (word.target old.1).IsFull := (word.trace old.1).target_isFull input.full
  have wf : (word.target old.1).WellFormed := (word.trace old.1).target_wellFormed
  have regular : (word.target old.1).incidence.IsRegular :=
    (word.target old.1).incidence.isRegular_of_isFull hfull
  have legalOnOld : (OperationTree.branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (T.steps.map Prod.snd) prefix_.length).Legal ⟨outputMolecule word old, Set.univ⟩ := by
    rw [oldOutput]
    exact tailLegal
  obtain ⟨legal, paid, context, output⟩ := c12_leaf_continuation_word_continued input word plans
    leaf oldLegal (T.steps.map Prod.snd) prefix_.length continued legalOnOld
  have newOutput : outputMolecule next leaf = prefix_ ++ q1217TallyComponents T := by
    rw [output, oldOutput, tailRun]
  refine ⟨legal, paid, ?_, ?_, ?_⟩
  · exact c12_continued_classified input word plans leaf prefix_
      (CutMolecule.optional (CutComponent.remainderOf (word.target old.1).incidence S))
      (q1217TallyComponents T) oldOutput newOutput context prefixClassified tailShapes
  · exact c12_continued_good_count input word plans leaf prefix_
      (CutMolecule.optional (CutComponent.remainderOf (word.target old.1).incidence S))
      (q1217TallyComponents T) oldOutput newOutput context positions good
  · have split := c12_fourCount_append prefix_ (q1217TallyComponents T)
    rw [q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic regular T]
      at split
    exact (congrArg GoodnessContext.fourCount newOutput).trans split

end

end Boltzmann.HardSphere.Proposition97Qualified
