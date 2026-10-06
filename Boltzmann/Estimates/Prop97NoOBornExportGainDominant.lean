module

public import Boltzmann.Estimates.Prop97ActualClauseGainDominantProducer
public import Boltzmann.Estimates.Prop97NoOBornExportBase

/-!
# The no-O-born trace export: the gain-dominant small-root branch

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85) and the
gain-dominant case of the small-root combination (Section 12).

GAIN's gain-dominant execution runs the complete UP tally on the source itself:
its word (`direct_gain_word`) deletes nothing, so no deletion creates an empty
end. Twins of the private execution and Output and of
`actual_clause_gain_dominant_small_root_producer_export`, with the same proofs
(the private helpers are opened from the original module) and the trace
conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd` added.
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

open private direct_gain_word direct_gain_word_card direct_gain_word_gain direct_gain_word_readback
  direct_good_positions_card full_no_top_fixed normal_count_le_rank tally_four_count
  nineFiftyOne_of_gain_dominance canonical_log_one
  from Boltzmann.Estimates.Prop97ActualClauseGainDominantProducer

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
variable {factorFamily : Family}

/-- The gain-dominant execution, with its deletion prefixes: the identity. -/
private theorem direct_gain_execution_traces
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source factorFamily d epsilon) :
    ∃ word : Word source d, (∀ β, (word.trace β).SplicesNoEmptyEnd) ∧
      Fintype.card (Leaf word) = 1 ∧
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
  refine ⟨word, fun _ => ODeletionPrefix.splicesNoEmptyEnd_done _ _, direct_gain_word_card T, ?_⟩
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

/-- The gain-dominant Output with the lower no-weak export and no O-born empty
end. -/
private theorem direct_gain_output_export_traces
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt
      source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (logOne : 1 ≤ |Real.log epsilon|)
    (dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  obtain ⟨word, traces, oneCase, perLeaf⟩ :=
    direct_gain_execution_traces noTwo clauseB lifespans input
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
    (fun leaf => (perLeaf leaf).2.2.2.2.2), traces⟩

namespace Proposition97Qualified.NoOBorn

/-- **The gain-dominant producer with the lower no-weak export and no O-born
empty end.** -/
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
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
            ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  refine ⟨1, by norm_num, le_rfl, ?_⟩
  intro parameters _compatible _sameL _sameGamma _small _ell family source noTwo clauseB
    lifespans _smallRoot dominant input _aligned
  exact direct_gain_output_export_traces noTwo clauseB lifespans input constants
    thirteenBound (canonical_log_one parameters) dominant

end Proposition97Qualified.NoOBorn

end
end Boltzmann.HardSphere
