module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB
public import Boltzmann.Estimates.Prop97ActualWholeRecollisionRhoBudget
public import Boltzmann.Estimates.Prop1217ActualWholeTallyGainCapacity
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop97WordRealization
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents
public import Mathlib.Data.Finset.Card

/-!
# The actual gain-dominant producer from the shared source clauses

The generic small-root target is common to regular and normalized-error
candidates. Its source package supplies NoTwoOvSegments, original Clause B
and all-line lifespans; it does not supply full regular membership. Execute
the same original complete UP word using precisely these natural facts.
The genuine physical input supplies fullness, and the actual canonical
parameter record supplies the logarithmic regime. The whole tally gives
classification, the once-gain ledger and the root/EMPTY count. This proves
the gain-dominant subbranch of that shared target, with no desired budget
or invented family membership premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
variable {factorFamily : Family}

private theorem full_no_top_fixed (M : RawIncidence) (full : M.IsFull) :
    M.NoCTopFixedEndIn Finset.univ Finset.univ := by
  intro port _member _kind _side fixed
  rw [M.portForm_of_intact (M.segmentIntact_univ _)] at fixed
  exact M.isFull_iff_no_fixedEnd.mp full _ fixed

private def direct_gain_word (source : InitialGainMolecule) (d : ℕ)
    (T : source.molecule.data.incidence.proposition1217Tally) : Word source d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := source.molecule.data
  trace _ := ODeletionPrefix.done source.molecule.data source.molecule.wellFormed
  tree _ := OperationTree.ofCuts source.molecule.data.incidence
    (Definition73RealAssociatedVariables d source.molecule.data.incidence)
    (T.steps.map Prod.snd) 0
  tree_certified _ := splitCertified_of_isCuttingSequence _
    (OperationTree.ofCuts_isCuttingSequence _ _ _ _)

private theorem gain_ext {data : MoleculeData} {first second : InitialGainSet data}
    (same : first.ends = second.ends) : first = second := by
  cases first
  cases second
  cases same
  rfl

private theorem direct_gain_word_gain
    (T : source.molecule.data.incidence.proposition1217Tally)
    (leaf : Leaf (direct_gain_word source d T)) :
    inheritedGain (direct_gain_word source d T) leaf = source.gain := by
  apply gain_ext
  ext bottom
  exact q1218_actual_initialGain_mem
    (ODeletionPrefix.done source.molecule.data source.molecule.wellFormed) source.gain bottom

private theorem direct_gain_word_readback
    (T : source.molecule.data.incidence.proposition1217Tally)
    (whole : T.start = Finset.univ) (leaf : Leaf (direct_gain_word source d T)) :
    leaf.2.Legal (initialState ((direct_gain_word source d T).target leaf.1)) ∧
      outputMolecule (direct_gain_word source d T) leaf = q1217TallyComponents T := by
  let V := Definition73RealAssociatedVariables d source.molecule.data.incidence
  let tree := OperationTree.ofCuts source.molecule.data.incidence V
    (T.steps.map Prod.snd) 0
  let canonical := OperationTree.branchOfCuts source.molecule.data.incidence V
    (T.steps.map Prod.snd) 0
  obtain ⟨cutting, _oneCase, legal, same⟩ := q1217_actual_tally_operation V T Set.univ
  have branchSame : leaf.2 = canonical :=
    (eq_cuttingBranch tree cutting leaf.2).trans
      (eq_cuttingBranch tree cutting canonical).symm
  rw [whole] at legal same
  constructor
  · change leaf.2.Legal (initialState source.molecule.data)
    rw [branchSame]
    exact legal
  · change (leaf.2.run (initialState source.molecule.data)).molecule = _
    rw [branchSame]
    exact congrArg OperationTree.State.molecule same

private theorem direct_gain_word_card
    (T : source.molecule.data.incidence.proposition1217Tally) :
    Fintype.card (Leaf (direct_gain_word source d T)) = 1 := by
  have oneCase := (q1217_actual_tally_operation
    (Definition73RealAssociatedVariables d source.molecule.data.incidence) T Set.univ).2.1
  rw [Proposition97Blueprint.card_leaf_eq_sum]
  calc
    _ = ∑ _first : (direct_gain_word source d T).preSplit.Branch, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro first _belongs
      rw [card_branch]
      exact oneCase
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_branch]
      rfl

private theorem range_filter_card (n : ℕ) (predicate : ℕ → Prop) :
    ((Finset.range n).filter predicate).card =
      ((List.range n).filter fun i => decide (predicate i)).length := by
  have rangeSame : (List.range n).toFinset = Finset.range n := by
    ext i
    simp
  have same := List.toFinset_card_of_nodup
    ((List.nodup_range (n := n)).filter fun i => decide (predicate i))
  rw [List.toFinset_filter, rangeSame] at same
  simpa only [decide_eq_true_eq] using same

private theorem direct_good_positions_card
    {data : MoleculeData} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) :
    (q1217ActualRefinementGoodPositions gain ctx ⟨mol, ctx.restriction⟩).card =
      ((List.range mol.length).filter fun i => ∃ X, mol[i]? = some X ∧
        InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X).length := by
  rcases ctx with ⟨eps, restriction, links, layers⟩
  unfold q1217ActualRefinementGoodPositions
  dsimp only
  let predicate := fun i => ∃ X, mol[i]? = some X ∧
    InitialGainGoodness.Component.IsGood gain
      (⟨eps, restriction, links, layers⟩ : GoodnessContext d data.incidence) (mol.take i) X
  calc
    _ = (@Finset.filter ℕ predicate (fun i => Classical.propDecidable (predicate i))
      (Finset.range mol.length)).card := by
      apply congrArg Finset.card
      ext i
      simp only [predicate, Finset.mem_filter]
    _ = ((List.range mol.length).filter fun i =>
      @decide (predicate i) (Classical.propDecidable (predicate i))).length :=
      range_filter_card mol.length predicate
    _ = _ := by
      apply congrArg List.length
      apply List.filter_congr
      intro i _member
      exact decide_eq_decide.mpr Iff.rfl

private theorem tally_four_count {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally) :
    GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount := by
  simp only [GoodnessContext.fourCount, ← List.countP_eq_length_filter,
    q1217TallyComponents, List.countP_map, proposition1217Tally.fourCount,
    proposition1217Run.fourCount]
  apply List.countP_congr
  intro sa _member
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    CutComponent.piece_remainderOf_isFour_iff M path acyclic regular sa.1 sa.2

private theorem normal_count_le_rank
    (two pair four components budget : ℕ) (rank : ℤ)
    (balance : (two : ℤ) + (pair : ℤ) = (four : ℤ) + rank - (components : ℤ))
    (fourBound : four ≤ components) (rankBound : rank.toNat ≤ budget) :
    two + pair ≤ budget := by
  omega

private theorem direct_gain_execution
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source factorFamily d epsilon) :
    ∃ word : Word source d, Fintype.card (Leaf word) = 1 ∧
      ∀ leaf : Leaf word,
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := epsilon) word leaf ∧
        source.gain.ends.card ≤ 2 * goodComponentCount input word leaf +
          4 * source.molecule.definition71Rho + goodEmptyCount input word leaf ∧
        badCount word leaf ≤ rootCard source ∧
        ∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB := by
  let N := source.molecule.data
  let wf := source.molecule.wellFormed
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull input.full
  have noTop := full_no_top_fixed N.incidence input.full
  obtain ⟨steps, fin, T, upTrace, _terminal, whole, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      noTwo Finset.univ noTop
  have inv : N.incidence.UpInvariant (⟨Finset.univ, ∅, ∅⟩ : UpState N.incidence) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun atom equal => False.elim ((Finset.singleton_ne_empty atom) equal.symm)⟩
  have mono : N.incidence.MonoProperty (⟨Finset.univ, ∅, ∅⟩ : UpState N.incidence) := by
    constructor
    · intro port belongs
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at belongs
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have fourBound : T.fourCount ≤ N.incidence.bondComponentNumber Finset.univ := by
    rw [four]
    have charged := N.incidence.toyUpTrace_count_le_full_components
      wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts upTrace.upTrace inv mono
    exact charged.trans (by
      rw [← N.incidence.def128_card_bondComponent, ← Finset.card_univ]
      exact Finset.card_filter_le _ _)
  have noExceptional := proposition1218_upRun_tally_noExceptional wf.linePathWellFormed
    wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      noTwo upTrace inv mono recorded
  have shapes : ∀ sa ∈ T.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
      N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
      N.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa belongs
    rcases T.elementary sa belongs with two | three | isFour | pair | fortyFour
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl isFour))
    · by_cases pairA : N.incidence.PieceIsThirtyThreeA sa.1 sa.2
      · exact Or.inr (Or.inr (Or.inr pairA))
      · exact ((noExceptional sa belongs).1 ⟨pair, pairA⟩).elim
    · exact ((noExceptional sa belongs).2 fortyFour).elim
  let word := direct_gain_word source d T
  have rootBudget : N.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount N.incidence ≤ rootCard source := by
    have original := N.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
      wf clauseB lifespans
    unfold rootCard Proposition97Blueprint.rootCard
    rw [LayerData.linesCrossingAt_top_eq_rootLines]
    simpa only [N, LayerData.rootLineNumber] using original
  refine ⟨word, direct_gain_word_card T, ?_⟩
  intro leaf
  obtain ⟨legal, outputSame⟩ := direct_gain_word_readback T whole leaf
  have gainSame := direct_gain_word_gain T leaf
  let ctx := goodnessContext input word leaf
  have goodSame : (q1217ActualRefinementGoodPositions source.gain ctx
      ⟨q1217TallyComponents T, ctx.restriction⟩).card =
      goodComponentCount input word leaf := by
    unfold goodComponentCount
    rw [outputSame, gainSame]
    exact direct_good_positions_card source.gain ctx (q1217TallyComponents T)
  have emptySame : (N.incidence.edgeFinset.filter fun edge =>
      InitialGainGoodness.Component.IsGoodEmptyEnd source.gain ctx edge).card =
      goodEmptyCount input word leaf := by
    unfold goodEmptyCount
    rw [gainSame]
    rfl
  obtain ⟨balance, capacity⟩ := q1217_actual_whole_tally_gain_capacity N wf regular input.full
    noTwo source.gain T whole shapes d ctx
  rw [goodSame, emptySame] at capacity
  have normalBound := normal_count_le_rank _ _ _ _ _ _ balance fourBound
    (q97_actual_whole_recollision_le_bare_rho source.molecule)
  have density : source.gain.ends.card ≤ 2 * goodComponentCount input word leaf +
      4 * source.molecule.definition71Rho + goodEmptyCount input word leaf := by
    omega
  have originalFour : GoodnessContext.fourCount (outputMolecule word leaf) = T.fourCount := by
    rw [outputSame]
    exact tally_four_count wf.linePathWellFormed wf.parentAcyclic regular T
  have bad : badCount word leaf ≤ rootCard source := by
    change GoodnessContext.fourCount (outputMolecule word leaf) +
      GoodnessContext.emptyEndCount N.incidence ≤ _
    rw [originalFour]
    exact (Nat.add_le_add_right fourBound _).trans rootBudget
  have noB : ∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB := by
    intro X member
    rw [outputSame] at member
    obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
    rcases shapes sa inSteps with two | three | isFour | pairA
    · exact c12_not_thirtyThreeB_of_shape (Or.inl ((CutComponent.piece_remainderOf_isTwo_iff
        N.incidence wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr two))
    · exact c12_not_thirtyThreeB_of_shape (Or.inr (Or.inl
        ((CutComponent.piece_remainderOf_isThree_iff N.incidence wf.linePathWellFormed
          wf.parentAcyclic regular sa.1 sa.2).mpr three)))
    · exact c12_not_thirtyThreeB_of_shape (Or.inr (Or.inr (Or.inl
        ((CutComponent.piece_remainderOf_isFour_iff N.incidence wf.linePathWellFormed
          wf.parentAcyclic regular sa.1 sa.2).mpr isFour))))
    · exact c12_not_thirtyThreeB_of_shape (Or.inr (Or.inr (Or.inr
        ((CutComponent.piece_remainderOf_isThirtyThreeA_iff N.incidence wf.linePathWellFormed
          wf.parentAcyclic regular sa.1 sa.2).mpr pairA))))
  refine ⟨legal, ?_, gainPaidOnce_of_legal input word leaf legal, density, bad, noB⟩
  intro i X atX
  have belongs := List.mem_of_getElem? atX
  rw [outputSame] at belongs
  obtain ⟨sa, inSteps, sameX⟩ := List.mem_map.mp belongs
  subst X
  let earlier := (outputMolecule word leaf).take i
  have oldClass : ctx.IsGood earlier ((CutComponent.remainderOf N.incidence sa.1).piece sa.2) ∨
      ctx.IsNormal earlier ((CutComponent.remainderOf N.incidence sa.1).piece sa.2) ∨
      GoodnessContext.IsBad ((CutComponent.remainderOf N.incidence sa.1).piece sa.2) := by
    rcases shapes sa inSteps with two | three | isFour | pairA
    · exact Or.inr (Or.inl (Or.inl ((CutComponent.piece_remainderOf_isTwo_iff
        N.incidence wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr two)))
    · have shape := (CutComponent.piece_remainderOf_isThree_iff N.incidence
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr three
      by_cases good : ctx.IsGoodThree earlier
          ((CutComponent.remainderOf N.incidence sa.1).piece sa.2)
      · exact Or.inl (Or.inl good)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨shape, good⟩)))
    · exact Or.inr (Or.inr ((CutComponent.piece_remainderOf_isFour_iff
        N.incidence wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr isFour))
    · have shape := (CutComponent.piece_remainderOf_isThirtyThreeA_iff N.incidence
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr pairA
      by_cases good : ctx.IsGoodThirtyThreeA
          ((CutComponent.remainderOf N.incidence sa.1).piece sa.2)
      · exact Or.inl (Or.inr (Or.inl good))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨shape, good⟩)))
  rw [gainSame]
  rcases oldClass with good | normal | isBad
  · exact Or.inl (InitialGainGoodness.Component.good_of_old source.gain ctx good)
  · rcases InitialGainGoodness.Component.old_normal_good_or_normal source.gain ctx normal with
      good | correctedNormal
    · exact Or.inl good
    · exact Or.inr (Or.inl correctedNormal)
  · exact Or.inr (Or.inr isBad)

private theorem good_count_lower_of_gain_dominance
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (leaf : Leaf word)
    (dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
    (density : source.gain.ends.card ≤ 2 * goodComponentCount input word leaf +
      4 * source.molecule.definition71Rho + goodEmptyCount input word leaf) :
    (2 / 9 : ℝ) * (source.definition71Rho : ℝ) ≤ (goodCount input word leaf : ℝ) := by
  have realDominant : (8 : ℝ) * (source.molecule.definition71Rho : ℝ) ≤
      (source.gain.ends.card : ℝ) := by exact_mod_cast dominant
  have realDensity : (source.gain.ends.card : ℝ) ≤
      2 * (goodComponentCount input word leaf : ℝ) +
        4 * (source.molecule.definition71Rho : ℝ) +
          (goodEmptyCount input word leaf : ℝ) := by exact_mod_cast density
  have originalRho : (source.definition71Rho : ℝ) =
      (source.molecule.definition71Rho : ℝ) + (source.gain.ends.card : ℝ) := by
    exact_mod_cast source.definition71Rho_eq
  have totalGood : (goodCount input word leaf : ℝ) =
      (goodComponentCount input word leaf : ℝ) + (goodEmptyCount input word leaf : ℝ) := by
    simp only [goodCount, Nat.cast_add]
  have emptyNonnegative : 0 ≤ (goodEmptyCount input word leaf : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem nineFiftyOne_of_gain_dominance
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (leaf : Leaf word)
    (dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
    (density : source.gain.ends.card ≤ 2 * goodComponentCount input word leaf +
      4 * source.molecule.definition71Rho + goodEmptyCount input word leaf)
    (bad : badCount word leaf ≤ rootCard source) :
    NineFiftyOne constants.toConstants input word leaf := by
  have gainPaid := good_count_lower_of_gain_dominance input word leaf dominant density
  have inverse : constants.cThirteen⁻¹ ≤ upsilon d / 9 := by
    have reciprocal := inv_anti₀ (div_pos (by norm_num : (0 : ℝ) < 9)
      (upsilon_pos d)) thirteenBound
    simpa only [inv_div] using reciprocal
  have paid : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
      (upsilon d / 2) * (goodCount input word leaf : ℝ) := by
    calc
      constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) ≤
          (upsilon d / 9) * (source.definition71Rho : ℝ) :=
        mul_le_mul_of_nonneg_right inverse (Nat.cast_nonneg _)
      _ = (upsilon d / 2) * ((2 / 9 : ℝ) * (source.definition71Rho : ℝ)) := by ring
      _ ≤ (upsilon d / 2) * (goodCount input word leaf : ℝ) :=
        mul_le_mul_of_nonneg_left gainPaid (div_nonneg (upsilon_pos d).le (by norm_num))
  have rootGap : 0 ≤ (rootCard source : ℝ) - (badCount word leaf : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr bad)
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast input.dimension
  have rootPaid : 0 ≤ ((d : ℝ) - 1) *
      ((rootCard source : ℝ) - (badCount word leaf : ℝ)) :=
    mul_nonneg (by linarith) rootGap
  have errorNonnegative : 0 ≤ errorLoss constants.toConstants factorFamily source := by
    cases factorFamily with
    | regular => exact le_rfl
    | error => exact mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  unfold NineFiftyOne
  change constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
    errorLoss constants.toConstants factorFamily source ≤ _
  linarith

private theorem canonical_log_one (parameters : Proposition325Parameters) :
    1 ≤ |Real.log parameters.epsilon| := by
  have terminalPositive : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact terminalPositive.trans parameters.A_terminal_cast_le_log

private theorem direct_gain_output
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (logOne : 1 ≤ |Real.log epsilon|)
    (dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card) :
    Nonempty (Output constants.toConstants input) := by
  obtain ⟨word, oneCase, perLeaf⟩ := direct_gain_execution noTwo clauseB lifespans input
  have baseOne : (1 : ℝ) ≤ constants.caseBase ^ source.molecule.data.incidence.atomCount :=
    one_le_pow₀ constants.caseBase_one
  have logPowerOne : (1 : ℝ) ≤ Real.rpow |Real.log epsilon|
      (constants.cStar * (source.definition71Rho : ℝ)) :=
    Real.one_le_rpow logOne
      (mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _))
  have leafPaid : (Fintype.card (Leaf word) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ)) := by
    rw [oneCase, Nat.cast_one]
    simpa only [one_mul] using
      mul_le_mul baseOne logPowerOne zero_le_one (zero_le_one.trans baseOne)
  refine ⟨{
    word := word
    legal := fun leaf => (perLeaf leaf).1
    leafCount := leafPaid
    classified := fun leaf => (perLeaf leaf).2.1
    paidOnce := fun leaf => (perLeaf leaf).2.2.1
    estimate := ?_ }⟩
  intro leaf
  exact nineFiftyOne_of_gain_dominance constants thirteenBound input word leaf dominant
    (perLeaf leaf).2.2.2.1 (perLeaf leaf).2.2.2.2.1

/-- The same Output, with the lower no-weak export: no leaf has a `{33B}`
component. -/
private theorem direct_gain_output_export
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (logOne : 1 ≤ |Real.log epsilon|)
    (dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  obtain ⟨word, oneCase, perLeaf⟩ := direct_gain_execution noTwo clauseB lifespans input
  have baseOne : (1 : ℝ) ≤ constants.caseBase ^ source.molecule.data.incidence.atomCount :=
    one_le_pow₀ constants.caseBase_one
  have logPowerOne : (1 : ℝ) ≤ Real.rpow |Real.log epsilon|
      (constants.cStar * (source.definition71Rho : ℝ)) :=
    Real.one_le_rpow logOne
      (mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _))
  have leafPaid : (Fintype.card (Leaf word) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ)) := by
    rw [oneCase, Nat.cast_one]
    simpa only [one_mul] using
      mul_le_mul baseOne logPowerOne zero_le_one (zero_le_one.trans baseOne)
  let output : Output constants.toConstants input :=
    { word := word
      legal := fun leaf => (perLeaf leaf).1
      leafCount := leafPaid
      classified := fun leaf => (perLeaf leaf).2.1
      paidOnce := fun leaf => (perLeaf leaf).2.2.1
      estimate := fun leaf => nineFiftyOne_of_gain_dominance constants thirteenBound input word
        leaf dominant (perLeaf leaf).2.2.2.1 (perLeaf leaf).2.2.2.2.1 }
  exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output
    (fun leaf => (perLeaf leaf).2.2.2.2.2)⟩

namespace Proposition97Qualified

/-- The actual gain-dominant branch needs only the source clauses present
in the shared small-root package. The one original UP execution supplies
the whole legal classified word, original root ledger and its actual estimate. -/
theorem actual_clause_gain_dominant_small_root_producer
    (d L Gamma : ℕ) (_dimension : 2 ≤ d) (constants : CombinationConstants)
    (thirteenBound : 9 / upsilon d ≤ constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (_ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_noTwo : source.molecule.data.incidence.NoTwoOvSegments)
        (_clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
          source.molecule.wellFormed layer)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_smallRoot : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (_aligned : ActualInputAligned parameters input),
        Nonempty (Output constants.toConstants input) := by
  refine ⟨1, by norm_num, le_rfl, ?_⟩
  intro parameters _compatible _sameL _sameGamma _small _ell family source noTwo clauseB
    lifespans _smallRoot dominant input _aligned
  exact direct_gain_output noTwo clauseB lifespans input constants
    thirteenBound (canonical_log_one parameters) dominant

/-- The same gain-dominant producer, with the lower no-weak export. -/
theorem actual_clause_gain_dominant_small_root_producer_export
    (d L Gamma : ℕ) (_dimension : 2 ≤ d) (constants : CombinationConstants)
    (thirteenBound : 9 / upsilon d ≤ constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (_ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_noTwo : source.molecule.data.incidence.NoTwoOvSegments)
        (_clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
          source.molecule.wellFormed layer)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_smallRoot : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (_aligned : ActualInputAligned parameters input),
        ∃ output : Output constants.toConstants input,
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  refine ⟨1, by norm_num, le_rfl, ?_⟩
  intro parameters _compatible _sameL _sameGamma _small _ell family source noTwo clauseB
    lifespans _smallRoot dominant input _aligned
  exact direct_gain_output_export noTwo clauseB lifespans input constants
    thirteenBound (canonical_log_one parameters) dominant

end Proposition97Qualified

end
end Boltzmann.HardSphere
