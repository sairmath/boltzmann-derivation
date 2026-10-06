module

public import Boltzmann.Estimates.Prop97NoOBornExportLargeRoot
public import Boltzmann.Estimates.Prop97NoOBornExportGainDominant
public import Boltzmann.Estimates.Prop97NoOBornExportRecSmall
public import Boltzmann.Estimates.Prop97NoOBornExportCaseA
public import Boltzmann.Estimates.Prop97NoOBornExportCaseB

/-!
# Proposition 9.7 with the lower no-weak export and no O-born empty end

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85), Reduction 1
(printed p. 135), Definition 12.8 (the layer refining) and the end of Section
13.5 (the `F^err` finale, printed p. 169).

Every word produced by Proposition 9.7 at the standard caps deletes either
nothing (the large-root UP word, the gain-dominant execution) or exactly a
completed original layer refinement (the recollision-small NONE/SOME
executions and Cases A and B of the recollision-large branch), and every
assembly step keeps these deletion prefixes. A completed refinement splices no
empty end (Definition 12.8(1): its deletions separate two cyclic clusters).
Hence the twin of `c12_prop97_export`, in the namespace
`Proposition97Qualified.NoOBorn`: the same constants, threshold and
quantifiers, every Output carrying, besides the lower no-weak export, the trace
conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd`, which gives the
Section 9.2 per-leaf hypothesis `NoOBornEmptyEndCore` of its per-leaf core
(`noOBornEmptyEndCore_of_traces_output`,
`noOBornEmptyEndCore_of_traces_normalizedOutput`).

The twins of Reduction 1 (`c12_reduction_one_complementary_export`), of the
small-root range (`c12_small_root_export`) and of the regular family
(`c12_prop97_regular_export`) are stated on the way. No published module is
changed: each twin has the proof of its original, with the twins of the
branch producers in place of the producers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale Boltzmann.HardSphere.Proposition97LargeRoot

open private exportScaleData from Boltzmann.Estimates.Prop97C12ReductionOneExport

noncomputable section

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
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
            ∀ β, (output.word.trace β).SplicesNoEmptyEnd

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
          Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
            ∀ β, (output.word.trace β).SplicesNoEmptyEnd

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
        Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
          ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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
    obtain ⟨output, exported, traces⟩ := produced
    exact ⟨q97ActualSomeCommonBaseOutput constants output, exported, traces⟩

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
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
                  ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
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

/-- **Proposition 9.7 at the standard caps with the lower no-weak export**, for
one constant tuple and one threshold: the regular family and the normalized
`F^err` candidates. -/
theorem c12_prop97_export (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        (∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            QualifiedMember (parameters.fParameters ell) .regular source →
            ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              ∃ output : Output constants.toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
                  ∀ β, (output.word.trace β).SplicesNoEmptyEnd) ∧
        (∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            Proposition97NormalizedError.Member (parameters.fParameters ell) source →
            ∀ input : Proposition97NormalizedError.SourceInput source d parameters.epsilon,
              ActualInputAligned parameters input.toQualifiedSourceInput →
              ∃ output : Proposition97NormalizedError.Output constants.toConstants input,
                NormalizedErrorLowerNoWeakExport output ∧
                  ∀ β, (output.word.trace β).SplicesNoEmptyEnd) := by
  obtain ⟨constants, caseBase, thirteen, relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary_export d L Gamma dimension positiveLayers
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := c12_small_root_export d L Gamma dimension
    constants thirteen epsilonZero positive complementary
  refine ⟨constants, caseBase, epsilonOne, onePositive, oneLe.trans small, ?_, ?_⟩
  · intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
    by_cases range : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)
    · exact smallRoot parameters compatible sameL sameGamma epsilonSmall ell source
        (SmallRootClauses.of_regular member) range input aligned
    · exact c12_largeRoot_output_export constants hbase largeRootGain member (le_of_not_gt range)
        (one_le_abs_log_epsilon parameters) input
  · intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
    by_cases range : (source.definition71Rho : ℝ) ≤
        constants.cStar * constants.cThirteen * (rootCard source : ℝ)
    · exact errorFinale_normalizedOutput_export constants.toConstants hbase member range
        (one_le_abs_log_epsilon parameters) input
    · have smallRootRange : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) :=
        smallRoot_of_errorRange constants.cTwelve_pos relation (Nat.cast_nonneg _)
          (lt_of_not_ge range)
      obtain ⟨out, exported, traces⟩ := smallRoot parameters compatible sameL sameGamma
        epsilonSmall ell source (SmallRootClauses.of_normalizedError member) smallRootRange
        input.toQualifiedSourceInput aligned
      exact ⟨normalizedOutput_of_output input out, normalizedOutput_of_output_export out exported,
        traces⟩

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn
