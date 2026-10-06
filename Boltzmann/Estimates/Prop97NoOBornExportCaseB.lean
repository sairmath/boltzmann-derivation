module

public import Boltzmann.Estimates.Prop97C12RecLargeCaseBOutput
public import Boltzmann.Estimates.Prop97NoOBornExportBase

/-!
# The no-O-born trace export: Case B of Proposition 12.11

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85), proof of
Proposition 12.11, second case (printed pp. 141–142), Definition 12.8.

Case B starts from the recollision-large frame (`c12RecLargeFrameWord`: the
completed original layer refinement `trace` above the selected layer, on its
single branch), assembles the leaf phases (`leafPhaseWord`) and continues each
leaf (`c12LeafContinuationWord`); every step keeps the prefix `trace`, which
splices no empty end (`q97ActualRecLargeUpperThinSource.completed`). Twins, in
the namespace `Proposition97Qualified.NoOBorn`, of
`c12_caseB_output_export_of_plans`, `C12RecLargeCaseBProducerExport` and
`c12_recLarge_caseB_producer_export` (with the original heartbeat budget), with
the same proofs and the trace conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

noncomputable section

section Plans

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **One plan per old leaf without new `{33B}` components gives a qualified
Output carrying the lower no-weak export.** -/
theorem c12_caseB_output_export_of_plans (constants : CombinationConstants)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (bound : ℕ)
    (traces : ∀ β, (word.trace β).SplicesNoEmptyEnd)
    (good : ∀ old : Leaf word, ∃ plan, C12CaseBPlanGoodNoB constants input word old plan bound)
    (count : ((Fintype.card (Leaf word) * bound : ℕ) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
  exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB, fun _ => traces _⟩

end Plans

section Producer

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.HardSphere.Proposition97ErrorFinale
open scoped BigOperators

open private caseBScaleData caseB_jOne_choose caseB_leaf_count caseB_parent_image caseB_parent_shape
  caseB_rank_credit caseB_upper_layer_thin caseB_upper_rank caseB_upper_sum_le
  from Boltzmann.Estimates.Prop97C12RecLargeCaseBOutput

/-- The Case B target of Proposition 12.11 with the lower no-weak export of
its Output. -/
def C12RecLargeCaseBProducerExport (d L Gamma : ℕ) (K : LayerSelectionConstants)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ physical : Proposition325Parameters,
    physical.DimensionCompatible d → physical.L = L → physical.Gamma = Gamma →
    physical.epsilon < epsilonZero →
    ∀ (ell : PositiveCumulantLayerIndex physical.L) (source : InitialGainMolecule),
      SmallRootClauses (physical.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      source.gain.ends.card < 8 * source.molecule.definition71Rho →
      ∀ (one : AtomLayer source.molecule.data.layers.bounds) (N : LabeledMolecule)
        (trace : ODeletionPrefix source.molecule.data N.data)
        (indices : ∀ layer : AtomLayer N.data.layers.bounds,
          (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ),
        q97ActualRecLargeUpperThinSource source.molecule N trace one physical.L physical.Gamma
          K indices →
        K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
          C12ChoiceTwo.layerR source one →
        (∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
          (layerSelectionLayerRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation later : ℝ) ≤
            K.cSix⁻¹ * C12ChoiceTwo.layerR source one) →
        (let R := actualGlobalThinRefinement N.data N.wellFormed indices
         let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
         let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
         K.cFive⁻¹ * C12ChoiceTwo.layerR source one ≤
           (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ)) →
        ∀ (family : Family) (input : QualifiedSourceInput source family d physical.epsilon),
          ∃ output : Output constants.toConstants input,
            Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
              ∀ β, (output.word.trace β).SplicesNoEmptyEnd

set_option maxHeartbeats 4000000 in
/-- **Case B of Proposition 12.11 with the lower no-weak export**, for every
threshold: no new leaf has a `{33B}` component. -/
theorem c12_recLarge_caseB_producer_export
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (caseBaseSixteen : 16 ≤ constants.caseBase)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cFive)
    (epsilonB : ℝ) :
    C12RecLargeCaseBProducerExport d L Gamma K constants epsilonB := by
  intro physical _compatible sameL sameGamma _small ell source clauses rootSmall gainSmall one N
    trace indices actual oneLower tail largeBottom family input
  subst sameL sameGamma
  classical
  -- Source facts.
  have layerRange : 1 ≤ ell.val ∧ ell.val ≤ physical.L := Finset.mem_Icc.mp ell.property
  have positiveLayers : 0 < physical.L := Nat.zero_lt_one.trans_le (layerRange.1.trans layerRange.2)
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ physical.L := by
    rw [clauses.highest]
    exact (physical.fParameters ell).ell_le_L
  have capsAll : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
        layer cluster ≤ (physical.Gamma : ℤ) :=
    fun layer cluster => ((clauses.carrier layer).2.2 cluster).2
  have rootLines : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
    have same : source.molecule.data.layers.rootLineNumber = rootCard source :=
      (Proposition97C12.rootCard_eq_rootLines_card source).symm
    rw [same]
    exact rootSmall
  have dimension : 1 ≤ d := by have := numeric.dimension; omega
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have rPos : 0 < C12ChoiceTwo.layerR source one := by
    have natural : 0 < source.molecule.definition71Rho := by omega
    have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by exact_mod_cast natural
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have gammaPositive : 1 ≤ (physical.fParameters ell).recollisionCap := by
    have credit := caseB_rank_credit (parameters := physical.fParameters ell) source one
      (capsAll one) (clauses.forests one)
    by_contra zero
    have isZero : (physical.fParameters ell).recollisionCap = 0 := by omega
    rw [isZero, zero_mul] at credit
    have rankZero : C12ChoiceTwo.layerR source one ≤ 0 := by
      change ((layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℕ) : ℝ) ≤ 0
      exact_mod_cast credit
    exact (not_le_of_gt rPos) rankZero
  have logOne : (1 : ℝ) ≤ |Real.log physical.epsilon| := by
    have capOne : (1 : ℝ) ≤ (physical.A physical.L : ℝ) := by
      exact_mod_cast physical.A_positive physical.L le_rfl
    exact capOne.trans physical.A_terminal_cast_le_log
  have atomBound : N.data.incidence.atomCount ≤ source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_injective trace.retainedAtomEmbedding
        trace.retainedAtomEmbedding.injective
  -- The same selected owner word.
  have owner := c12_recLarge_same_selected_owner_word_of_forests
    (parameters := physical.fParameters ell) (family := family) (epsilon := physical.epsilon)
    source N trace clauses.noTwo one d physical.L K cEight constants input clauses.lowest layerCap
    clauses.clauseB clauses.forests gammaPositive numeric.eightTwo numeric.fiveThin
    numeric.sixGrowth numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower
    numeric.rootConstants gainSmall rootLines oneLower tail indices actual
  rcases owner with smallBottom | ⟨thin, plus, _thinIndex, _botThin, thinPlus, plusIndex, _plusTop,
      _plusForest, _interval, countLower, rest⟩
  · exact absurd smallBottom (not_lt.mpr largeBottom)
  obtain ⟨_markedRun, T, _finalEmpty, _Tstart, _Tsteps, noB, no44, fourLeNz, nzPlusLt, quarter,
    _gainLower, _goodEq, _runFacts, rest⟩ := rest
  obtain ⟨_P, _Pstart, _Prem, _Psteps, _Pfour, _Pcount, _Pshapes, _PnoB, _Pno44, _PinY, _Prun,
    rest⟩ := rest
  have specialized := rest (caseBScaleData source.molecule.data.incidence d physical.epsilon
    physical.epsilon_positive) rfl
  obtain ⟨nativeEps, tree, _treeCases, _treeCertified, branchFacts, _programCases,
    _programCertified, _nativeFacts, cuttingPhase, _phaseCases, _phaseBound, _phaseCertified,
    _originalFacts, _assembledCard, assembledBound, leafFacts⟩ := specialized
  -- The objects of the owner word.
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
  let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
  let A := R.atomsThinIcc bot plus
  let Y := N.data.incidence.p1211MarkedUnion A X
  let F := generalCutOutputData N.data N.wellFormed Y true
  let frame := c12RecLargeFrameWord source d N trace
  let oldF : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
  let originalD := caseBScaleData source.molecule.data.incidence d physical.epsilon
    physical.epsilon_positive
  let currentD := q1218_actual_prefix_splittingData trace originalD
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true currentD
  let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full '' (input.support ∩ originalCell input frame oldF)
  let support : Set (Definition94Variables d F.incidence) :=
    (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) '' originalBase
  let gain := q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain frame oldF) true
  let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, support, F.links, F.layers⟩
  let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R actual.empty
    actual.ordered bot plus X T
  let word : Word source d :=
    leafPhaseWord input (c12RecLargeFrameWord source d N trace) (fun _ => cuttingPhase)
  -- Common bounds.
  have full : N.data.IsFull := actual.full
  have noTwoN : N.data.incidence.NoTwoOvSegments := q1218_actual_prefix_noTwo trace clauses.noTwo
  have lowestN : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact clauses.lowest
  have highestN : N.data.layers.bounds.ellHi ≤ physical.L := by
    rw [← trace.bounds_eq]
    exact layerCap
  let upperN : ℕ := ∑ layer : AtomLayer N.data.layers.bounds,
    if one.val < layer.val then
      layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0
  have upperBound : (upperN : ℝ) ≤ (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := by
    have same := caseB_upper_rank source.molecule N trace clauses.forests one
    change ((∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer
      else 0 : ℕ) : ℝ) ≤ _
    rw [same]
    exact caseB_upper_sum_le source one physical.L K clauses.lowest layerCap tail
  have depthLe := C12ChoiceTwo.caseB_depth_le N.data.layers.bounds physical.L physical.Gamma
    lowestN highestN (AtomLayer.cast trace.bounds_eq one) thin plus thinPlus plusIndex
  obtain ⟨nPos, fiveRate, costPaid, targetPaid⟩ := C12ChoiceTwo.caseB_common source d physical.L
    physical.Gamma positiveLayers K cEight constants layerCap numeric.eightTwo numeric.sixGrowth
    numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower fiveDebt
    numeric.rootConstants numeric.thirteen gainSmall rootLines one oneLower
    (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ)
    (p1211ThinDepth N.data.layers.bounds physical.Gamma bot thin) depthLe countLower
    trace.stepCount upperN actual.tailBudget upperBound
  obtain ⟨_cPos, cG, cJOne, cJUp⟩ := C12ChoiceTwo.caseB_rates d physical.L physical.Gamma
    positiveLayers
  have emptyBudget := q97_actual_prefix_component_empty_budget_of_source_clauses source
    clauses.clauseB clauses.lifespans trace
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have gNonneg : (0 : ℝ) ≤ (physical.Gamma : ℝ) := Nat.cast_nonneg _
  have fullComponents : ∀ S : Finset N.data.incidence.Atom,
      (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ≤
        N.data.incidence.bondComponentNumber Finset.univ := by
    intro S
    have subset := Finset.card_le_card (Finset.filter_subset (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S) Finset.univ)
    simpa only [Finset.card_univ, N.data.incidence.def128_card_bondComponent] using subset
  -- The upper layers above `ℓ1` and their components.
  have upperLayers := caseB_upper_layer_thin source.molecule N trace one physical.L physical.Gamma
    K indices actual
  have upperBudget := c12_recLarge_above_thin_component_budget
    (parameters := physical.fParameters ell) source.molecule N clauses.clauseB clauses.forests
    trace one physical.L K indices actual bot
  dsimp only at upperBudget
  rw [← upperLayers] at upperBudget
  refine c12_caseB_output_export_of_plans constants input word
    (2 ^ (Finset.univ : Finset N.data.incidence.Atom).card)
    (fun _ => (ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement _ _ _
      actual.completed : trace.SplicesNoEmptyEnd)) ?_ ?_
  · intro prior
    obtain ⟨_targetEq, _traceEq, priorLegal, _cellEq, native, _nativeLegal, _cellsEq,
      _restrictionEq, imageEq, refined, runEq, steps, valid, nativeMol, parentMol, _takes,
      _gets⟩ := leafFacts prior
    obtain ⟨_bLegal, _sound, _restrSub, elementary, fourEq, countLe, _ownerFamily, origins,
      _index, _charged, _gainLe, J, Jcard, _Jimage, evidence, apart, _layersGe, _Jsplit,
      _Jdisjoint, _JcardSum, Jhalf, _J1layers, _Juplayers⟩ := branchFacts refined
    let output := refined.run ⟨q1217TallyComponents actualT, support⟩
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    let positions := q1217ActualRefinementGoodPositions gain ctx output
    let bad := q1217FinalBadIndices F gain outputCtx output.molecule
    have countLe' : T.toproposition1217Run.thirtyThreeACount ≤ positions.card + bad.card := countLe
    have imageSame : q1217ActualOutputState N.data N.wellFormed Y true d ''
        (goodnessContext input word prior).restriction = output.restriction :=
      imageEq.trans (congrArg OperationTree.State.restriction runEq)
    have boundOne : 1 ≤ 2 ^ (Finset.univ : Finset N.data.incidence.Atom).card :=
      Nat.one_le_two_pow
    have emptyReal : (N.data.incidence.bondComponentNumber Finset.univ : ℝ) +
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
        (source.molecule.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) := by
      exact_mod_cast emptyBudget
    by_cases caseG : T.toproposition1217Run.thirtyThreeACount ≤ 2 * positions.card
    · -- Continue after the kept history with the complement of `Y`.
      obtain ⟨Tc, _TcStart, _TcNoB, _TcNo44, _TcStepShapes, TcShapes, _TcFourRead, TcFour,
        TcRun⟩ := c12_band_complement_tally N.data N.wellFormed full noTwoN R actual.empty
          actual.ordered bot plus Y (N.data.incidence.p1211_markedUnion_subset A X)
          (N.data.incidence.p1211_markedUnion_closed A X)
      let e := outputAtomEmbedding N.data N.wellFormed Y true
      let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
        (CutComponent.remainderOf N.data.incidence (Finset.univ \ (Y \ sa.1.map e))).piece
          (sa.2.map e)
      obtain ⟨_tcCut, _tcOne, TcLegal, TcRunEq⟩ := TcRun d (steps.map parentPiece) Set.univ
      have parentSame := parentMol.trans (congrArg (fun p => List.append p
          (CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y))))
        (caseB_parent_image N.data N.wellFormed Y steps))
      obtain ⟨prefixShapes, goodReflect, _⟩ := c12_recLarge_same_owner_history_good_readback
        input word prior R actual.empty actual.ordered bot plus X T noB no44 output origins
        elementary steps (fun sa h => (valid sa h).1) nativeMol parentSame imageSame
      have lengthSame : output.molecule.length = (steps.map parentPiece).length := by
        have := congrArg List.length nativeMol
        rw [List.length_map] at this
        rw [List.length_map]
        exact this
      have goodPos : ∀ i ∈ positions, i < (steps.map parentPiece).length ∧
          ∃ Z, (outputMolecule word prior)[i]? = some Z ∧
            InitialGainGoodness.Component.IsGood (inheritedGain word prior)
              (goodnessContext input word prior) ((outputMolecule word prior).take i) Z := by
        intro i member
        have unfolded := Finset.mem_filter.mp member
        obtain ⟨Z, atZ, goodZ⟩ := unfolded.2
        refine ⟨?_, goodReflect i Z atZ goodZ⟩
        rw [← lengthSame]
        exact Finset.mem_range.mp unfolded.1
      have prefixClassified : ∀ i Xc, i < (steps.map parentPiece).length →
          (outputMolecule word prior)[i]? = some Xc →
            InitialGainGoodness.Component.IsGood (inheritedGain word prior)
                (goodnessContext input word prior) ((outputMolecule word prior).take i) Xc ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word prior)
                (goodnessContext input word prior) ((outputMolecule word prior).take i) Xc ∨
              GoodnessContext.IsBad Xc := by
        intro i Xc inside atX
        have inside' : i < output.molecule.length := by
          rw [lengthSame]
          exact inside
        obtain ⟨origZ, atOrig, classifiedOrig⟩ := prefixShapes i (output.molecule[i]'inside')
          (List.getElem?_eq_getElem inside')
        rw [atX] at atOrig
        obtain rfl := Option.some.inj atOrig
        exact classifiedOrig
      have nativeFour : GoodnessContext.fourCount (steps.map
          (fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
            (CutComponent.remainderOf F.incidence sa.1).piece sa.2)) = T.fourCount := by
        rw [← nativeMol]
        exact fourEq
      have prefixFour : GoodnessContext.fourCount (steps.map parentPiece) = T.fourCount :=
        (c12_recLarge_same_owner_optional_complement_bad_bound input word prior Y steps T.fourCount
          (fun sa h => (valid sa h).1) nativeFour parentMol).1
      have goodLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 8 ≤
          (positions.card : ℝ) := by
        have caseGReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
            2 * (positions.card : ℝ) := by exact_mod_cast caseG
        linarith only [quarter, caseGReal]
      have fourYLe : (GoodnessContext.fourCount (steps.map parentPiece) : ℝ) ≤
          K.cFive⁻¹ * (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) := by
        rw [prefixFour]
        linarith only [fourLeNz, nzPlusLt]
      have fourCLe : (Tc.fourCount : ℝ) ≤
          (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ) +
            (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by
        have := TcFour.trans (Nat.add_le_add_left (fullComponents (Finset.univ \ Y)) _)
        exact_mod_cast this
      have plusBudget := c12_recLarge_above_thin_component_budget
        (parameters := physical.fParameters ell) source.molecule N clauses.clauseB clauses.forests
        trace one physical.L K indices actual plus
      have UcLe : (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ) ≤
          (source.molecule.data.layers.rootLineNumber : ℝ) + 2 * (trace.stepCount : ℝ) +
            2 * ((physical.Gamma : ℝ) + 1) * (upperN : ℝ) := by
        have cast : ((N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℕ) : ℝ) ≤
            ((source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
              2 * ((physical.Gamma + 1) * upperN) : ℕ) : ℝ) := by exact_mod_cast plusBudget
        push_cast at cast
        linarith only [cast]
      have pay := C12ChoiceTwo.caseB_G_pay (upsilon d) (d : ℝ) _ _ _ (positions.card : ℝ)
        (GoodnessContext.fourCount (steps.map parentPiece) : ℝ) (Tc.fourCount : ℝ)
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) K.cFive⁻¹
        (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ)
        (N.data.incidence.bondComponentNumber Finset.univ : ℝ)
        (source.molecule.data.layers.rootLineNumber : ℝ) (trace.stepCount : ℝ) (upperN : ℝ)
        (physical.Gamma : ℝ) uPos dNonneg nPos goodLower fourYLe fourCLe UcLe emptyReal fiveRate
        cG costPaid targetPaid
      have regularN : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull full
      have inventory := c12_recLarge_same_owner_exceptional_inventory N.data N.wellFormed regularN
        R actual.empty actual.ordered bot plus X T noB no44 output.molecule origins
      have nativeMol' : output.molecule = steps.map
          (fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
            (CutComponent.remainderOf F.incidence sa.1).piece sa.2) := nativeMol
      have prefixNoB : ∀ Z ∈ steps.map parentPiece, ¬ Z.IsThirtyThreeB := by
        intro Z member
        obtain ⟨sa, saIn, rfl⟩ := List.mem_map.mp member
        have nativeIn : (CutComponent.remainderOf F.incidence sa.1).piece sa.2 ∈ output.molecule := by
          rw [nativeMol']
          exact List.mem_map.mpr ⟨sa, saIn, rfl⟩
        obtain ⟨notB, not44⟩ := inventory _ nativeIn
        have shape := caseB_parent_shape N.data N.wellFormed regularN Y sa.1 sa.2 (valid sa saIn).1
          (elementary _ nativeIn) notB not44
        have one : sa.1.map e = sa.1.image
            (fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := by
          rw [Finset.map_eq_image]
          rfl
        have two : sa.2.map e = sa.2.image
            (fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := by
          rw [Finset.map_eq_image]
          rfl
        change ¬ ((CutComponent.remainderOf N.data.incidence (Finset.univ \ (Y \ sa.1.map e))).piece
          (sa.2.map e)).IsThirtyThreeB
        rw [one, two]
        exact c12_not_thirtyThreeB_of_shape shape
      exact ⟨_, c12_caseB_continued_plan_good_noB constants input word prior dimension priorLegal
        (steps.map parentPiece) (Finset.univ \ Y) parentMol Tc TcShapes TcLegal TcRunEq positions
        goodPos prefixClassified prefixNoB pay _ boundOne⟩
    · have smallGood : 2 * positions.card < T.toproposition1217Run.thirtyThreeACount :=
        not_le.mp caseG
      have supportNonempty : (goodnessContext input word prior).restriction.Nonempty := by
        by_contra blank
        rw [Set.not_nonempty_iff_eq_empty] at blank
        have outputBlank : output.restriction = ∅ := by
          rw [← imageSame, blank]
          exact Set.image_empty _
        have badEmpty : bad = ∅ := q97_actual_empty_support_final_bad_eq_empty
          (generalCutOutputData_wellFormed N.data N.wellFormed Y true) gain outputCtx outputBlank
          output.molecule
        rw [badEmpty, Finset.card_empty] at countLe'
        omega
      have Jcard' : J.card = bad.card := Jcard
      have Jlarge : T.toproposition1217Run.thirtyThreeACount < 2 * J.card := by omega
      have insideCell : (goodnessContext input word prior).restriction ⊆
          (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹' output.restriction := by
        intro z zIn
        change q1217ActualOutputState N.data N.wellFormed Y true d z ∈ output.restriction
        rw [← imageSame]
        exact Set.mem_image_of_mem _ zIn
      have upperCost : (N.data.incidence.bondComponentNumber (Finset.univ.filter
          (fun a : N.data.incidence.Atom =>
            (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)) : ℝ) +
          (N.data.incidence.bondComponentNumber Finset.univ : ℝ) +
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
          2 * (source.molecule.data.layers.rootLineNumber : ℝ) + 3 * (trace.stepCount : ℝ) +
            2 * ((physical.Gamma : ℝ) + 1) * (upperN : ℝ) := by
        have cast : ((N.data.incidence.bondComponentNumber (Finset.univ.filter
            (fun a : N.data.incidence.Atom =>
              (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)) : ℕ) : ℝ) ≤
            ((source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
              2 * ((physical.Gamma + 1) * upperN) : ℕ) : ℝ) := by exact_mod_cast upperBudget
        push_cast at cast
        linarith only [cast, emptyReal]
      rcases Jhalf with jOne | jUp
      · -- `J_1` carries half of `J`: the better of Choices 1/3 and Choice 2.
        have J1Nonempty : (J.filter (fun pr =>
            (N.data.layers.atomLayer pr.1).val = one.val)).Nonempty :=
          Finset.card_pos.mp (by omega)
        have BLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 16 ≤
            ((J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card : ℝ) := by
          have natural : T.toproposition1217Run.thirtyThreeACount <
              4 * (J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card := by
            omega
          have real : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
              4 * ((J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card : ℝ) := by
            exact_mod_cast natural.le
          linarith only [quarter, real]
        have inside : (goodnessContext input word prior).restriction ⊆
            (trace.stateTransport '' originalBase) ∩
              (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹' output.restriction := by
          intro z zIn
          refine ⟨?_, insideCell zIn⟩
          obtain ⟨y, ⟨x, ⟨xs, _⟩, rfl⟩, rfl⟩ := zIn
          refine ⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x,
            ⟨x, ⟨xs, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, ?_⟩
          simp only [stageMap, MeasurableEquiv.apply_symm_apply]
          rfl
        obtain ⟨selected, ownerMap, T13, injOn, ownerLines, pairs, T13start, T13classified,
          T13noB, choiceOne, choiceThree⟩ := c12_recLarge_jOne_choice13_completion_noB
            (parameters := physical.fParameters ell) clauses.noTwo clauses.forests input N trace one
            (capsAll one) Y originalD rfl actualT tree refined J evidence apart
            (goodnessContext input word prior).restriction inside
            (q97_actual_leaf_segment_constant input word prior) supportNonempty J1Nonempty
            (inheritedGain word prior)
        obtain ⟨r2, C2, r2Le, Qcard, C2four⟩ := c12_recLarge_jOne_choice_two_chain input N trace one
          clauses.noTwo (clauses.forests one) selected ownerMap injOn ownerLines
          (fun c hc => by
            obtain ⟨pr, _, h1, _⟩ := pairs c hc
            exact ⟨pr.1, h1⟩)
        have S13le := Nat.add_le_add_left (fullComponents (Finset.univ \ selected.biUnion
          (fun c => N.data.incidence.componentOfClass
            (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one)) c)))
          (N.data.incidence.bondComponentNumber (Finset.univ.filter
            (fun a : N.data.incidence.Atom =>
              (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)))
        rcases caseB_jOne_choose (upsilon d) (d : ℝ) _ _ _ _
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ) _ _ _ _ _ _ _ _ _ _ _ _
            uPos dNonneg gNonneg nPos choiceOne choiceThree S13le Qcard r2Le
            (by omega) BLower cJOne upperCost costPaid targetPaid with pay13 | pay2
        · exact ⟨_, c12_caseB_tally_plan_good_noB constants input word prior dimension T13 T13start
            T13classified T13noB pay13 _ boundOne⟩
        · obtain ⟨pr, prMember⟩ := J1Nonempty
          exact ⟨_, c12_caseB_chain_plan_good_noB constants input word prior dimension C2
            ⟨pr.1, Finset.mem_univ _⟩ pay2 _ le_rfl⟩
      · -- `J_up` carries half of `J`: its Choice13 completion.
        have JupNonempty : (J.filter (fun pr =>
            one.val < (N.data.layers.atomLayer pr.1).val)).Nonempty :=
          Finset.card_pos.mp (by omega)
        have BLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 16 ≤
            ((J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card : ℝ) := by
          have natural : T.toproposition1217Run.thirtyThreeACount <
              4 * (J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card := by
            omega
          have real : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
              4 * ((J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card : ℝ) := by
            exact_mod_cast natural.le
          linarith only [quarter, real]
        have aboveUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            one.val < (N.data.layers.atomLayer pr.1).val :=
          fun pr member => (Finset.mem_filter.mp member).2
        have evidenceUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            N.data.incidence.ActualUniformStrongPairPorts currentD
              (goodnessContext input word prior).restriction pr.1 pr.2 ∧
            N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 := by
          intro pr member
          have read := evidence pr (Finset.mem_filter.mp member).1
          exact ⟨c12_actualUniformStrongPairPorts_mono insideCell read.2.2.2.2, read.2.2.2.1⟩
        have apartUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            ∀ other ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
              pr ≠ other → Disjoint (pairAtoms pr) (pairAtoms other) :=
          fun pr member other otherMember ne =>
            apart pr (Finset.mem_filter.mp member).1 other (Finset.mem_filter.mp otherMember).1 ne
        rcases c12_recLarge_jUp_completion_noB (parameters := physical.fParameters ell) source N trace
            clauses.clauseB clauses.forests clauses.lifespans capsAll one physical.L K indices actual
            clauses.lowest layerCap noTwoN currentD (goodnessContext input word prior).restriction
            (q97_actual_leaf_segment_constant input word prior) _ JupNonempty aboveUp evidenceUp
            apartUp (inheritedGain word prior) with
            blank | ⟨Tup, TupStart, TupClassified, TupNoB, TupBound⟩
        · exact absurd blank supportNonempty.ne_empty
        · have kappaNonneg : 0 ≤ upsilon d ^ 2 /
              (8 * (upsilon d * ((physical.Gamma : ℝ) + 1) + (d : ℝ)) * (physical.L : ℝ)) := by
            positivity
          have pay := C12ChoiceTwo.caseB_J_pay (d : ℝ) _ _ _ _ _ _ _ _ nPos kappaNonneg dNonneg
            TupBound BLower cJUp le_rfl costPaid targetPaid
          exact ⟨_, c12_caseB_tally_plan_good_noB constants input word prior dimension Tup TupStart
            TupClassified TupNoB pay _ boundOne⟩
  · have univCard : (Finset.univ : Finset N.data.incidence.Atom).card = N.data.incidence.atomCount := by
      simp only [Finset.card_univ, Identity.card]
    rw [univCard]
    exact caseB_leaf_count caseBaseSixteen (zero_le_one.trans constants.cStar_one) logOne
      assembledBound atomBound source.definition71Rho

end Producer

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn
