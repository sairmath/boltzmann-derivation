module

public import Boltzmann.Estimates.Prop97C12ReductionOne
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB
public import Boltzmann.Estimates.Prop97LargeRootShapes
public import Boltzmann.Estimates.Prop97ActualClauseGainDominantProducer

/-!
# Reduction 1 and P9.7 at the standard caps with the lower no-weak export (cc)

Locked arXiv:2408.07818v3, Proposition 9.3(2) with the lower gaps (9.23)
(printed pp. 78-82), Proposition 9.7 (printed pp. 84-85) and Reduction 1
(printed p. 135).

The Sec 9.2 consumer of a P9.7 Output reads `LowerNoWeakExport` on its
`{33B}` leaves.  The recollision-small branch carries it; the other branches
have no `{33B}` component at all: GAIN's gain-dominant UP execution, the
large-root UP word (`c12_largeRoot_output_export`), Case A's Choice 2 word and
the Case B leaves.  Hence, for the published common constants and one positive
threshold:

* `c12_reduction_one_complementary_export`: the complementary small-root
  producer, every Output with the export;
* `c12_small_root_export`: the whole small-root range;
* `c12_prop97_regular_export`: Proposition 9.7 at the standard caps for the
  regular family, every Output with the export.

Nonclaims: the normalized-error outputs and the Chapter 15 caps are outside
this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale Boltzmann.HardSphere.Proposition97LargeRoot

noncomputable section

/-- A splitting datum carrying only the given scale. -/
private def exportScaleData (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (positive : 0 < epsilon) : M.SplittingData d where
  eps := epsilon
  eps_pos := positive
  x := fun _ => 0
  v := fun _ => 0
  t := fun _ => 0
  initialLink := fun _ _ => False
  initialLink_symm := fun _ _ link => link
  precedesCut := fun _ _ => False
  freeEndOrBondIn := fun _ _ => False
  layer := fun _ => 0

/-- **The large-root Output with the lower no-weak export**: the UP word has
no `{33B}` component. -/
theorem c12_largeRoot_output_export (constants : CombinationConstants) {d : ℕ}
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {source : InitialGainMolecule} (member : QualifiedMember parameters family source)
    (hlarge : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ))
    {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : QualifiedSourceInput source family d epsilon) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  obtain ⟨bounded, qual⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have noB : ∀ leaf : Leaf (largeRootWord (d := d) input.full epsilon P),
      ∀ X ∈ outputMolecule (largeRootWord (d := d) input.full epsilon P) leaf,
        ¬ X.IsThirtyThreeB := by
    intro leaf X member
    rw [qualified_outputMolecule input.full P leaf] at member
    exact c12_not_thirtyThreeB_of_shape
      (source.molecule.data.incidence.largeRoot_upRunPieces_shape
        source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
        (source.molecule.data.incidence.isRegular_of_isFull input.full)
        source.molecule.wellFormed.atomsHaveTwoTopPorts
        source.molecule.wellFormed.atomsHaveTwoBottomPorts qual.noTwoOvSegments
        (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
        P.run.run X member)
  cases family with
  | regular =>
      have hF : source.ExactIsFRepresentative parameters := bounded
      have hlinks : RegularLinkQualification source := qual.regularLinks
      let output : Output constants.toConstants input :=
        { word := largeRootWord (d := d) input.full epsilon P
          legal := fun leaf => largeRootWord_legal input.full P leaf
          leafCount := qualified_leafCount constants.toConstants hbase hlog input P
          classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
          paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
          estimate := fun leaf => by
            obtain ⟨hb, hcount⟩ := qualified_regular_count source hF input qual.noTwoOvSegments
              hlinks.atMostTwo P leaf
            exact largeRoot_nineFiftyOne_regular_of_count input.dimension constants.cTwelve_pos
              hthirteen hlarge hb hcount }
      exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB⟩
  | error =>
      have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
      have hstar := largeRoot_cTwelve_le_cStar_mul_cThirteen constants.cTwelve_pos
        constants.cStar_one hthirteen
      let output : Output constants.toConstants input :=
        { word := largeRootWord (d := d) input.full epsilon P
          legal := fun leaf => largeRootWord_legal input.full P leaf
          leafCount := qualified_leafCount constants.toConstants hbase hlog input P
          classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
          paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
          estimate := fun leaf => by
            have hb := qualified_error_count source hE input P leaf
            exact largeRoot_nineFiftyOne_error_of_count input.dimension constants.cTwelve_pos
              constants.cThirteen_pos hstar hlarge hb }
      exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB⟩

/-- The complementary small-root target with the lower no-weak export. -/
def ComplementarySmallRootProducerExport (d L Gamma : ℕ) (constants : CombinationConstants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      SmallRootClauses (parameters.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      source.gain.ends.card < 8 * source.molecule.definition71Rho →
      ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        ∃ output : Output constants.toConstants input,
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output

/-- The small-root target with the lower no-weak export. -/
def SmallRootProducerExport (d L Gamma : ℕ) (constants : CombinationConstants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      SmallRootClauses (parameters.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        ∃ output : Output constants.toConstants input,
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output

/-- **Reduction 1 with the lower no-weak export.** -/
theorem c12_reduction_one_complementary_export (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      constants.cTwelve ≤ constants.cStar * constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ComplementarySmallRootProducerExport d L Gamma constants epsilonZero := by
  have produced := half_common_full_profile_root_paid_constants d L Gamma dimension positiveLayers
  dsimp only at produced
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, fields, fiveDebt, _tenDebt, caseBase,
    rootConstants, _residual, thirteenPayment, directGain, largeRootGain, casePayment, gainPayment,
    gammaPayment, rootPayment⟩ := produced
  have numeric := q97_actual_some_selected_half_numeric_of_common_powers dimension constants fields
    rootConstants largeRootGain casePayment
  obtain ⟨_threePower, _fourPower, _fivePower, _large, fiveTwo, _six, _seven, _ten, _eightTwo,
    _fiveThin, _sixGrowth, _sevenGrowth, _hierarchy, _fiveEight, _scale, _tenPower, _twelvePower,
    _weakThin, fivePayment, tenPayment, _top, _strongThin⟩ := fields
  have fiveThin : 2 * K.cFive⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    exact fiveTwo
  have caseBaseTwo : 2 ≤ constants.caseBase := by rw [caseBase]; norm_num
  have caseB := c12_recLarge_caseB_producer_export constants numeric (by rw [caseBase]; norm_num)
    fiveDebt 1
  obtain ⟨epsilonSmall, smallPositive, smallOne, recSmallProducer⟩ :=
    actual_selected_all_layer_half_output_uniform_of_source_clauses constants numeric fiveThin
      caseBase fivePayment tenPayment thirteenPayment gammaPayment rootPayment gainPayment
  have twelvePositive : 0 < constants.cTwelve := constants.cTwelve_pos
  have relation : constants.cTwelve ≤ constants.cStar * constants.cThirteen := by
    have threePower : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    have enlarge : constants.cTwelve ≤ 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve := by
      nlinarith only [threePower, twelvePositive]
    have thirteen := enlarge.trans largeRootGain
    have starOne := constants.cStar_one
    have thirteenPositive : 0 < constants.cThirteen := constants.cThirteen_pos
    nlinarith only [thirteen, starOne, thirteenPositive]
  refine ⟨q97ActualSomeBranchwiseCaseConstants constants,
    q97_actual_some_branchwise_case_constants_fixed_base constants caseBase, directGain, relation,
    largeRootGain, min epsilonSmall 1, lt_min smallPositive one_pos, min_le_right _ _, ?_⟩
  intro physical compatible sameL sameGamma small ell source clauses rootSmall gainSmall input
    _aligned
  have rootSmall' : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) :=
    rootSmall
  by_cases recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)
  · obtain ⟨_packet, outputs⟩ := recSmallProducer physical compatible sameL sameGamma
      (small.trans_le (min_le_left _ _)) ell source clauses rootSmall' gainSmall recSmall
      .regular input
    exact outputs (exportScaleData source.molecule.data.incidence d physical.epsilon
      physical.epsilon_positive) rfl
  · -- The recollision-large branch: Case A or Case B on the same prefix.
    subst sameL sameGamma
    have layerCap : source.molecule.data.layers.bounds.ellHi ≤ physical.L := by
      rw [clauses.highest]
      exact (physical.fParameters ell).ell_le_L
    have caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
          layer cluster ≤ (physical.Gamma : ℤ) :=
      fun layer cluster => ((clauses.carrier layer).2.2 cluster).2
    obtain ⟨_rhoPositive, _layersPositive, _gammaPositive, one, oneLower, tailStrong, _credit,
        N, trace, indices, actual⟩ :=
      q97_actual_recLarge_upper_refinement_source source d physical.L physical.Gamma K input.full
        clauses.lowest layerCap clauses.forests caps numeric.fiveThin numeric.hierarchy gainSmall
        (not_le.mpr (lt_of_not_ge recSmall))
    have tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation later : ℝ) ≤
          K.cSix⁻¹ * C12ChoiceTwo.layerR source one :=
      fun later above => (tailStrong later above).1.trans (tailStrong later above).2.le
    have rootLines : (source.molecule.data.layers.rootLineNumber : ℝ) <
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
      have same : source.molecule.data.layers.rootLineNumber = rootCard source :=
        (Proposition97C12.rootCard_eq_rootLines_card source).symm
      rw [same]
      exact rootSmall'
    have produced : ∃ output : Output constants.toConstants input,
        Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
      by_cases smallBottom :
          let R := actualGlobalThinRefinement N.data N.wellFormed indices
          let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
          let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
          (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
            K.cFive⁻¹ * C12ChoiceTwo.layerR source one
      · exact c12_recLarge_same_owner_small_bottom_choice_two_output_export_of_facts ell source N
          trace clauses.lowest clauses.highest clauses.lifespans clauses.carrier clauses.clauseB
          clauses.forests clauses.noTwo input one K cEight constants caseBaseTwo numeric.eightTwo
          numeric.sixGrowth numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower
          fiveDebt numeric.rootConstants numeric.thirteen gainSmall rootLines oneLower tail indices
          actual smallBottom
      · exact caseB physical compatible rfl rfl (small.trans_le (min_le_right _ _)) ell
          source clauses rootSmall' gainSmall one N trace indices actual oneLower tail
          (le_of_not_gt smallBottom) .regular input
    obtain ⟨output, exported⟩ := produced
    exact ⟨q97ActualSomeCommonBaseOutput constants output, exported⟩

/-- **The small-root range with the lower no-weak export**: GAIN's
gain-dominant producer and the complementary branch. -/
theorem c12_small_root_export (d L Gamma : ℕ) (hd : 2 ≤ d)
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (epsilonZero : ℝ) (positive : 0 < epsilonZero)
    (complementary : ComplementarySmallRootProducerExport d L Gamma constants epsilonZero) :
    ∃ epsilonOne : ℝ, 0 < epsilonOne ∧ epsilonOne ≤ epsilonZero ∧
      SmallRootProducerExport d L Gamma constants epsilonOne := by
  obtain ⟨epsilonGain, gainPositive, _, dominant⟩ :=
    actual_clause_gain_dominant_small_root_producer_export d L Gamma hd constants thirteenBound
  refine ⟨min epsilonZero epsilonGain, lt_min positive gainPositive, min_le_left _ _, ?_⟩
  intro parameters compatible sameL sameGamma small ell source clauses smallRoot input aligned
  by_cases gainDominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card
  · exact dominant parameters compatible sameL sameGamma
      (lt_of_lt_of_le small (min_le_right _ _)) ell .regular source clauses.noTwo
      clauses.clauseB clauses.lifespans smallRoot gainDominant input aligned
  · exact complementary parameters compatible sameL sameGamma
      (lt_of_lt_of_le small (min_le_left _ _)) ell source clauses smallRoot
      (lt_of_not_ge gainDominant) input aligned

/-- **Proposition 9.7 at the standard caps for the regular family, with the
lower no-weak export**, for one constant tuple and one threshold. -/
theorem c12_prop97_regular_export (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            QualifiedMember (parameters.fParameters ell) .regular source →
            ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              ∃ output : Output constants.toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  obtain ⟨constants, caseBase, thirteen, _relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary_export d L Gamma dimension positiveLayers
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := c12_small_root_export d L Gamma dimension
    constants thirteen epsilonZero positive complementary
  refine ⟨constants, caseBase, epsilonOne, onePositive, oneLe.trans small, ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
  by_cases range : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)
  · exact smallRoot parameters compatible sameL sameGamma epsilonSmall ell source
      (SmallRootClauses.of_regular member) range input aligned
  · have hlog : 1 ≤ |Real.log parameters.epsilon| := by
      have capOne : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
        exact_mod_cast parameters.A_positive parameters.L le_rfl
      exact capOne.trans parameters.A_terminal_cast_le_log
    exact c12_largeRoot_output_export constants hbase largeRootGain member (le_of_not_gt range)
      hlog input

end

end Boltzmann.HardSphere.Proposition97Qualified
