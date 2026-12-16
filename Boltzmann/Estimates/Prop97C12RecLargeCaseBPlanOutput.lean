module

public import Boltzmann.Estimates.Prop97C12RecLargeCaseBLeafPlans
public import Boltzmann.Estimates.Prop97C12RecLargeCaseBPayment
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB

/-!
# From correct leaf plans to a qualified Output (cc, P12.11)

Locked arXiv:2408.07818v3, proofs of Propositions 12.5 and 12.11 (printed
pp. 132-142) and the estimate (9.51) (printed p. 79).

A plan of an old leaf is *correct* (`C12CaseBPlanGood`) when its program has
a bounded number of cases and every new leaf over the old leaf is legal, pays
the gain once, is classified and satisfies (9.51).  One correct plan per old
leaf gives a qualified `Output` (`c12_caseB_output_of_plans`).

The three kinds of plans are correct as soon as their score pays the target
(`c12_caseB_continued_plan_good`, `c12_caseB_tally_plan_good`,
`c12_caseB_chain_plan_good`); the scalar payments of the three kinds of
leaves of Case B are `C12ChoiceTwo.caseB_G_pay` and `C12ChoiceTwo.caseB_J_pay`.

Nonclaims: no choice of plan for a particular word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section

namespace C12ChoiceTwo

/-- **The payment of a continued leaf.** -/
theorem caseB_G_pay (u D c n target goodN fourY fourC empty fiveInv Uc Vc H sigma U g : ℝ)
    (uPos : 0 < u) (DNonneg : 0 ≤ D) (nPos : 0 < n)
    (goodLower : n / 8 ≤ goodN) (fourYLe : fourY ≤ fiveInv * n) (fourCLe : fourC ≤ Uc + Vc)
    (UcLe : Uc ≤ H + 2 * sigma + 2 * (g + 1) * U) (VcEmpty : Vc + empty ≤ H + sigma)
    (fiveRate : D * fiveInv ≤ u / 64) (cLe : c ≤ u / 32)
    (costPaid : D * (2 * H + 3 * sigma + 2 * (g + 1) * U) ≤ c / 2 * n)
    (targetPaid : target < c / 2 * n) :
    target ≤ u / 2 * goodN - D * (fourY + fourC + empty) := by
  have halfGood : u / 2 * (n / 8) ≤ u / 2 * goodN :=
    mul_le_mul_of_nonneg_left goodLower (by positivity)
  have fiveCost : D * fourY ≤ D * (fiveInv * n) := mul_le_mul_of_nonneg_left fourYLe DNonneg
  have fiveCost' : D * (fiveInv * n) ≤ u / 64 * n := by
    have := mul_le_mul_of_nonneg_right fiveRate nPos.le
    linarith only [this]
  have restCost : D * (fourC + empty) ≤ D * (2 * H + 3 * sigma + 2 * (g + 1) * U) := by
    apply mul_le_mul_of_nonneg_left _ DNonneg
    linarith only [fourCLe, UcLe, VcEmpty]
  have cn : c / 2 * n ≤ u / 64 * n := by
    have := mul_le_mul_of_nonneg_right cLe nPos.le
    linarith only [this]
  have expand : D * (fourY + fourC + empty) = D * fourY + D * (fourC + empty) := by ring
  have unPos : 0 < u * n := mul_pos uPos nPos
  linarith only [halfGood, fiveCost, fiveCost', restCost, cn, costPaid, targetPaid, expand, unPos]

/-- **The payment of a replaced leaf** with gain `κ B` up to a debit `X`. -/
theorem caseB_J_pay (D c n target score kappa B X cost : ℝ) (nPos : 0 < n)
    (kappaNonneg : 0 ≤ kappa) (DNonneg : 0 ≤ D)
    (lower : kappa * B - D * X ≤ score) (BLower : n / 16 ≤ B) (cLe : c ≤ kappa / 16)
    (XLe : X ≤ cost) (costPaid : D * cost ≤ c / 2 * n) (targetPaid : target < c / 2 * n) :
    target ≤ score := by
  have gain : kappa * (n / 16) ≤ kappa * B := mul_le_mul_of_nonneg_left BLower kappaNonneg
  have rate : c * n ≤ kappa / 16 * n := mul_le_mul_of_nonneg_right cLe nPos.le
  have debit : D * X ≤ D * cost := mul_le_mul_of_nonneg_left XLe DNonneg
  nlinarith only [gain, rate, debit, lower, costPaid, targetPaid]

end C12ChoiceTwo

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **A correct plan** of an old leaf: at most `bound` cases, and every new
leaf over it is a correct Output leaf. -/
def C12CaseBPlanGood (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (plan : C12LeafPlan word old) (bound : ℕ) : Prop :=
  ∀ plans : ∀ o : Leaf word, C12LeafPlan word o, plans old = plan →
    (c12LeafContinuationProgram (d := d) word plans old).subCases ≤ bound ∧
    ∀ leaf : Leaf (c12LeafContinuationWord input word plans),
      c12LeafContinuationWordOldLeaf input word plans leaf = old →
      leaf.2.Legal (initialState ((c12LeafContinuationWord input word plans).target leaf.1)) ∧
        GainPaidOnce (epsilon := epsilon) (c12LeafContinuationWord input word plans) leaf ∧
        Classified input (c12LeafContinuationWord input word plans) leaf ∧
        NineFiftyOne constants.toConstants input (c12LeafContinuationWord input word plans) leaf

/-- **One correct plan per old leaf gives a qualified Output.** -/
theorem c12_caseB_output_of_plans (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (bound : ℕ)
    (good : ∀ old : Leaf word, ∃ plan, C12CaseBPlanGood constants input word old plan bound)
    (count : ((Fintype.card (Leaf word) * bound : ℕ) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))) :
    Nonempty (Output constants.toConstants input) := by
  choose plans planGood using good
  let next := c12LeafContinuationWord input word plans
  have each : ∀ leaf : Leaf next,
      leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := epsilon) next leaf ∧
        Classified input next leaf ∧ NineFiftyOne constants.toConstants input next leaf :=
    fun leaf => (planGood (c12LeafContinuationWordOldLeaf input word plans leaf) plans rfl).2
      leaf rfl
  have sum : ∑ old : Leaf word, (c12LeafContinuationProgram (d := d) word plans old).subCases ≤
      Fintype.card (Leaf word) * bound := by
    calc
      _ ≤ ∑ _old : Leaf word, bound := Finset.sum_le_sum fun old _ => (planGood old plans rfl).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have cardNat : Fintype.card (Leaf next) ≤ Fintype.card (Leaf word) * bound := by
    rw [c12_leaf_continuation_word_card input word plans]
    exact sum
  have cardReal : (Fintype.card (Leaf next) : ℝ) ≤ ((Fintype.card (Leaf word) * bound : ℕ) : ℝ) := by
    exact_mod_cast cardNat
  exact ⟨{ word := next
           legal := fun leaf => (each leaf).1
           leafCount := cardReal.trans count
           classified := fun leaf => (each leaf).2.2.1
           paidOnce := fun leaf => (each leaf).2.1
           estimate := fun leaf => (each leaf).2.2.2 }⟩

/-- **A continued leaf plan is correct** when its score pays the target. -/
theorem c12_caseB_continued_plan_good (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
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
          GoodnessContext.IsBad X)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * (positions.card : ℝ) -
        (d : ℝ) * ((GoodnessContext.fourCount prefix_ : ℝ) + (T.fourCount : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundOne : 1 ≤ bound) :
    C12CaseBPlanGood constants input word old
      (.continueWith (T.steps.map Prod.snd) prefix_.length) bound := by
  intro plans planned
  refine ⟨?_, ?_⟩
  · rw [c12_leaf_continuation_program_cases_continue word plans old _ _ planned]
    exact boundOne
  intro leaf oldLeaf
  obtain ⟨legal, paid, classified, goodLe, four⟩ := c12_continuation_continued_leaf input word
    plans leaf old oldLeaf oldLegal prefix_ S oldOutput T tailShapes tailLegal tailRun planned
    positions good prefixClassified
  refine ⟨legal, paid, classified, ?_⟩
  apply C12ChoiceTwo.c12_nineFiftyOne_of_score input constants _ leaf dimension
  subst oldLeaf
  have badEq : (badCount (c12LeafContinuationWord input word plans) leaf : ℝ) =
      (GoodnessContext.fourCount prefix_ : ℝ) + (T.fourCount : ℝ) +
        (GoodnessContext.emptyEndCount
          (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℝ) := by
    change ((GoodnessContext.fourCount (outputMolecule (c12LeafContinuationWord input word plans) leaf) +
      GoodnessContext.emptyEndCount
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℕ) : ℝ) = _
    rw [four]
    push_cast
    ring
  have goodReal : (positions.card : ℝ) ≤
      (goodComponentCount input (c12LeafContinuationWord input word plans) leaf : ℝ) := by
    exact_mod_cast goodLe
  have scaled := mul_le_mul_of_nonneg_left goodReal
    (by have := upsilon_pos d; positivity : (0 : ℝ) ≤ upsilon d / 2)
  rw [badEq]
  linarith only [pay, scaled]

/-- **A plan replacing the leaf by a complete tally is correct** when the
tally is classified in the old context and its score pays the target. -/
theorem c12_caseB_tally_plan_good (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
    (tally : (word.target old.1).incidence.proposition1217Tally)
    (whole : tally.start = Finset.univ)
    (classified : ∀ i X, (q1217TallyComponents tally)[i]? = some X →
      InitialGainGoodness.Component.IsGood (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        InitialGainGoodness.Component.IsNormal (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        GoodnessContext.IsBad X)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * ((goodnessContext input word old).goodCount (q1217TallyComponents tally) : ℝ) -
        (d : ℝ) * ((tally.fourCount : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundOne : 1 ≤ bound) :
    C12CaseBPlanGood constants input word old
      (.replaceBy (OperationTree.ofCuts _ _ (tally.steps.map Prod.snd) 0)
        (splitCertified_of_isCuttingSequence _
          (OperationTree.ofCuts_isCuttingSequence _ _ (tally.steps.map Prod.snd) 0))) bound := by
  intro plans planned
  refine ⟨?_, ?_⟩
  · rw [c12_leaf_continuation_program_cases_replace word plans old _ _ planned,
      OperationTree.subCases_eq_one_of_isCuttingSequence _
        (OperationTree.ofCuts_isCuttingSequence _ _ _ 0)]
    exact boundOne
  intro leaf oldLeaf
  obtain ⟨legal, paid, classifiedLeaf, goodLe, four⟩ := c12_continuation_tally_leaf input word
    plans leaf old oldLeaf tally planned whole classified
  refine ⟨legal, paid, classifiedLeaf, ?_⟩
  apply C12ChoiceTwo.c12_nineFiftyOne_of_score input constants _ leaf dimension
  subst oldLeaf
  have badEq : (badCount (c12LeafContinuationWord input word plans) leaf : ℝ) =
      (tally.fourCount : ℝ) +
        (GoodnessContext.emptyEndCount
          (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℝ) := by
    change ((GoodnessContext.fourCount (outputMolecule (c12LeafContinuationWord input word plans) leaf) +
      GoodnessContext.emptyEndCount
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℕ) : ℝ) = _
    rw [four]
    push_cast
    ring
  have goodReal : (((goodnessContext input word
      (c12LeafContinuationWordOldLeaf input word plans leaf)).goodCount
        (q1217TallyComponents tally) : ℕ) : ℝ) ≤
      (goodComponentCount input (c12LeafContinuationWord input word plans) leaf : ℝ) := by
    exact_mod_cast goodLe
  have scaled := mul_le_mul_of_nonneg_left goodReal
    (by have := upsilon_pos d; positivity : (0 : ℝ) ≤ upsilon d / 2)
  rw [badEq]
  linarith only [pay, scaled]

/-- **A plan replacing the leaf by a complete Choice 2 chain is correct**
when its score pays the target. -/
theorem c12_caseB_chain_plan_good (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
    (C : C12ChoiceTwo.Chain (word.target old.1) epsilon
      (C12ChoiceTwo.physicalSupport input (word.trace old.1)) Finset.univ ∅)
    (nonempty : (Finset.univ : Finset (word.target old.1).incidence.Atom).Nonempty)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * (Fintype.card C.Q : ℝ) -
        (d : ℝ) * ((C.fourTotal : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundLarge : 2 ^ (Finset.univ : Finset (word.target old.1).incidence.Atom).card ≤ bound) :
    C12CaseBPlanGood constants input word old
      (.replaceBy (C.wordTree (C12ChoiceTwo.fullChart ((word.trace old.1).target_isFull input.full)))
        (c12_chain_wordTree_certified ((word.trace old.1).target_isFull input.full) C)) bound := by
  intro plans planned
  refine ⟨?_, ?_⟩
  · rw [c12_leaf_continuation_program_cases_replace word plans old _ _ planned]
    exact (c12_chain_wordTree_subCases _ C).trans boundLarge
  intro leaf oldLeaf
  obtain ⟨legal, paid, classifiedLeaf, goodLe, four⟩ := c12_continuation_chain_leaf input word
    plans leaf old oldLeaf C nonempty planned
  refine ⟨legal, paid, classifiedLeaf, ?_⟩
  apply C12ChoiceTwo.c12_nineFiftyOne_of_score input constants _ leaf dimension
  subst oldLeaf
  have badEq : (badCount (c12LeafContinuationWord input word plans) leaf : ℝ) =
      (C.fourTotal : ℝ) +
        (GoodnessContext.emptyEndCount
          (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℝ) := by
    change ((GoodnessContext.fourCount (outputMolecule (c12LeafContinuationWord input word plans) leaf) +
      GoodnessContext.emptyEndCount
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence : ℕ) : ℝ) = _
    rw [four]
    push_cast
    ring
  have goodReal : (Fintype.card C.Q : ℝ) ≤
      (goodComponentCount input (c12LeafContinuationWord input word plans) leaf : ℝ) := by
    exact_mod_cast goodLe
  have scaled := mul_le_mul_of_nonneg_left goodReal
    (by have := upsilon_pos d; positivity : (0 : ℝ) ≤ upsilon d / 2)
  rw [badEq]
  linarith only [pay, scaled]

/-! ## Plans whose new leaves have no `{33B}` component -/

/-- The output of a continued leaf is the kept prefix followed by the tail. -/
theorem c12_continuation_continued_output
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (plans : ∀ old : Leaf word, C12LeafPlan word old)
    (leaf : Leaf (c12LeafContinuationWord input word plans))
    (oldLegal : (c12LeafContinuationWordOldLeaf input word plans leaf).2.Legal
      (initialState (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1)))
    (prefix_ : (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.CutMolecule)
    (S : Finset (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.Atom)
    (oldOutput : outputMolecule word (c12LeafContinuationWordOldLeaf input word plans leaf) =
      prefix_ ++ CutMolecule.optional (CutComponent.remainderOf
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence S))
    (T : (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.proposition1217Tally)
    (tailLegal : (OperationTree.branchOfCuts
      (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence
      (Definition73RealAssociatedVariables d
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence)
      (T.steps.map Prod.snd) prefix_.length).Legal
        ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf
          (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence S),
          Set.univ⟩)
    (tailRun : (OperationTree.branchOfCuts
      (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence
      (Definition73RealAssociatedVariables d
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence)
      (T.steps.map Prod.snd) prefix_.length).run
        ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf
          (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence S),
          Set.univ⟩ =
      ⟨prefix_ ++ q1217TallyComponents T, Set.univ⟩)
    (continued : plans (c12LeafContinuationWordOldLeaf input word plans leaf) =
      .continueWith (T.steps.map Prod.snd) prefix_.length) :
    ∀ X : (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.CutComponent,
      X ∈ (outputMolecule (c12LeafContinuationWord input word plans) leaf :
        (word.target (c12LeafContinuationWordOldLeaf input word plans leaf).1).incidence.CutMolecule) →
      X ∈ prefix_ ∨ X ∈ q1217TallyComponents T := by
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have legalOnOld : (OperationTree.branchOfCuts (word.target old.1).incidence
      (Definition73RealAssociatedVariables d (word.target old.1).incidence)
      (T.steps.map Prod.snd) prefix_.length).Legal ⟨outputMolecule word old, Set.univ⟩ := by
    rw [oldOutput]
    exact tailLegal
  obtain ⟨_legal, _paid, _context, output⟩ := c12_leaf_continuation_word_continued input word
    plans leaf oldLegal (T.steps.map Prod.snd) prefix_.length continued legalOnOld
  have newOutput : (outputMolecule (c12LeafContinuationWord input word plans) leaf :
      (word.target old.1).incidence.CutMolecule) = prefix_ ++ q1217TallyComponents T := by
    rw [output, oldOutput, tailRun]
  intro X member
  rw [newOutput] at member
  exact List.mem_append.mp member

/-- **A plan whose new leaves have no `{33B}` component.** -/
def C12CaseBPlanGoodNoB (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (plan : C12LeafPlan word old) (bound : ℕ) : Prop :=
  C12CaseBPlanGood constants input word old plan bound ∧
    ∀ plans : ∀ o : Leaf word, C12LeafPlan word o, plans old = plan →
      ∀ leaf : Leaf (c12LeafContinuationWord input word plans),
        c12LeafContinuationWordOldLeaf input word plans leaf = old →
        ∀ X ∈ outputMolecule (c12LeafContinuationWord input word plans) leaf,
          ¬ X.IsThirtyThreeB

/-- **One plan per old leaf without new `{33B}` components gives a qualified
Output carrying the lower no-weak export.** -/
theorem c12_caseB_output_export_of_plans (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (bound : ℕ)
    (good : ∀ old : Leaf word, ∃ plan, C12CaseBPlanGoodNoB constants input word old plan bound)
    (count : ((Fintype.card (Leaf word) * bound : ℕ) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  choose plans planGood using good
  let next := c12LeafContinuationWord input word plans
  have each : ∀ leaf : Leaf next,
      leaf.2.Legal (initialState (next.target leaf.1)) ∧
        GainPaidOnce (epsilon := epsilon) next leaf ∧
        Classified input next leaf ∧ NineFiftyOne constants.toConstants input next leaf :=
    fun leaf => ((planGood (c12LeafContinuationWordOldLeaf input word plans leaf)).1 plans rfl).2
      leaf rfl
  have noB : ∀ leaf : Leaf next, ∀ X ∈ outputMolecule next leaf, ¬ X.IsThirtyThreeB :=
    fun leaf => (planGood (c12LeafContinuationWordOldLeaf input word plans leaf)).2 plans rfl
      leaf rfl
  have sum : ∑ old : Leaf word, (c12LeafContinuationProgram (d := d) word plans old).subCases ≤
      Fintype.card (Leaf word) * bound := by
    calc
      _ ≤ ∑ _old : Leaf word, bound :=
        Finset.sum_le_sum fun old _ => ((planGood old).1 plans rfl).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have cardNat : Fintype.card (Leaf next) ≤ Fintype.card (Leaf word) * bound := by
    rw [c12_leaf_continuation_word_card input word plans]
    exact sum
  have cardReal : (Fintype.card (Leaf next) : ℝ) ≤ ((Fintype.card (Leaf word) * bound : ℕ) : ℝ) := by
    exact_mod_cast cardNat
  let output : Output constants.toConstants input :=
    { word := next
      legal := fun leaf => (each leaf).1
      leafCount := cardReal.trans count
      classified := fun leaf => (each leaf).2.2.1
      paidOnce := fun leaf => (each leaf).2.1
      estimate := fun leaf => (each leaf).2.2.2 }
  exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB⟩

/-- A continued plan without new `{33B}` components. -/
theorem c12_caseB_continued_plan_good_noB (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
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
          GoodnessContext.IsBad X)
    (prefixNoB : ∀ X ∈ prefix_, ¬ X.IsThirtyThreeB)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * (positions.card : ℝ) -
        (d : ℝ) * ((GoodnessContext.fourCount prefix_ : ℝ) + (T.fourCount : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundOne : 1 ≤ bound) :
    C12CaseBPlanGoodNoB constants input word old
      (.continueWith (T.steps.map Prod.snd) prefix_.length) bound := by
  refine ⟨c12_caseB_continued_plan_good constants input word old dimension oldLegal prefix_ S
    oldOutput T tailShapes tailLegal tailRun positions good prefixClassified pay bound boundOne, ?_⟩
  intro plans planned leaf oldLeaf X member
  subst oldLeaf
  rcases c12_continuation_continued_output input word plans leaf oldLegal prefix_ S
      oldOutput T tailLegal tailRun planned X member with inPrefix | inTail
  · exact prefixNoB X inPrefix
  · exact c12_not_thirtyThreeB_of_shape (tailShapes X inTail)

/-- A tally plan without new `{33B}` components. -/
theorem c12_caseB_tally_plan_good_noB (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
    (tally : (word.target old.1).incidence.proposition1217Tally)
    (whole : tally.start = Finset.univ)
    (classified : ∀ i X, (q1217TallyComponents tally)[i]? = some X →
      InitialGainGoodness.Component.IsGood (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        InitialGainGoodness.Component.IsNormal (inheritedGain word old)
          (goodnessContext input word old) ((q1217TallyComponents tally).take i) X ∨
        GoodnessContext.IsBad X)
    (tallyNoB : ∀ X ∈ q1217TallyComponents tally, ¬ X.IsThirtyThreeB)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * ((goodnessContext input word old).goodCount (q1217TallyComponents tally) : ℝ) -
        (d : ℝ) * ((tally.fourCount : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundOne : 1 ≤ bound) :
    C12CaseBPlanGoodNoB constants input word old
      (.replaceBy (OperationTree.ofCuts _ _ (tally.steps.map Prod.snd) 0)
        (splitCertified_of_isCuttingSequence _
          (OperationTree.ofCuts_isCuttingSequence _ _ (tally.steps.map Prod.snd) 0))) bound := by
  refine ⟨c12_caseB_tally_plan_good constants input word old dimension tally whole classified pay
    bound boundOne, ?_⟩
  intro plans planned leaf oldLeaf X member
  subst oldLeaf
  obtain ⟨_legal, _paid, _context, output⟩ :=
    c12_leaf_continuation_word_replaced_tally input word plans leaf tally planned whole
  rw [output] at member
  exact tallyNoB X member

/-- A Choice 2 chain plan; its new leaves have no `{33B}` component. -/
theorem c12_caseB_chain_plan_good_noB (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (dimension : 1 ≤ d)
    (C : C12ChoiceTwo.Chain (word.target old.1) epsilon
      (C12ChoiceTwo.physicalSupport input (word.trace old.1)) Finset.univ ∅)
    (nonempty : (Finset.univ : Finset (word.target old.1).incidence.Atom).Nonempty)
    (pay : (source.definition71Rho : ℝ) / constants.cThirteen ≤
      upsilon d / 2 * (Fintype.card C.Q : ℝ) -
        (d : ℝ) * ((C.fourTotal : ℝ) +
          (GoodnessContext.emptyEndCount (word.target old.1).incidence : ℝ)))
    (bound : ℕ) (boundLarge : 2 ^ (Finset.univ : Finset (word.target old.1).incidence.Atom).card ≤ bound) :
    C12CaseBPlanGoodNoB constants input word old
      (.replaceBy (C.wordTree (C12ChoiceTwo.fullChart ((word.trace old.1).target_isFull input.full)))
        (c12_chain_wordTree_certified ((word.trace old.1).target_isFull input.full) C)) bound := by
  refine ⟨c12_caseB_chain_plan_good constants input word old dimension C nonempty pay bound
    boundLarge, ?_⟩
  intro plans planned leaf oldLeaf X member
  subst oldLeaf
  let old := c12LeafContinuationWordOldLeaf input word plans leaf
  have hfull : (word.target old.1).IsFull := (word.trace old.1).target_isFull input.full
  have wf : (word.target old.1).WellFormed := (word.trace old.1).target_wellFormed
  have regular : (word.target old.1).incidence.IsRegular :=
    (word.target old.1).incidence.isRegular_of_isFull hfull
  obtain ⟨branch, outputSame, _cellsSame, _legalIff⟩ :=
    c12_leaf_continuation_word_replaced_branch input word plans leaf _ _ planned
  obtain ⟨_branchLegal, branchRun⟩ := C.wordTree_run hfull nonempty branch
  have output : outputMolecule (c12LeafContinuationWord input word plans) leaf =
      (word.target old.1).incidence.section14RecordedPieces C.steps :=
    outputSame.trans branchRun
  rw [output] at member
  obtain ⟨i, position⟩ := List.getElem?_of_mem member
  exact c12_not_thirtyThreeB_of_shape (C12ChoiceTwo.recorded_shape wf regular C position)

end

end Boltzmann.HardSphere.Proposition97Qualified
