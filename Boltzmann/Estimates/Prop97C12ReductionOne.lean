module

public import Boltzmann.Estimates.Prop97C12RecLargeCaseBOutput
public import Boltzmann.Estimates.Prop97ActualFullProfileRootPaidConstants
public import Boltzmann.Estimates.Prop97ErrorFinaleGainDominant
public import Boltzmann.Estimates.Prop97LargeRootProducer

/-!
# Reduction 1 closed (cc)

Locked arXiv:2408.07818v3, Reduction 1 (printed p. 135) and Propositions
12.3, 12.5, 12.11 and 12.17-12.18 (printed pp. 129-160), with the `F^err`
finale (printed p. 169).

The published common constants (`half_common_full_profile_root_paid_constants`,
chosen before `ε` from `d`, `L`, `Γ` only) satisfy every field read by the
recollision-small producer, by Case A and by Case B of Proposition 12.11
(`c12_recLarge_caseB_producer`).  Hence:

* `c12_reduction_one_complementary`: one constant tuple (with the branchwise
  case base `2^36`) and one positive threshold give
  `ComplementarySmallRootProducer`, with no Reduction 1 hypothesis and no
  universal premise on `{33A}` goodness;
* `c12_reduction_one_normalized_error`: with GAIN's gain-dominant producer,
  the normalized-error I2 producer `ActualNormalizedErrorProducer` of the
  `F^err` finale for the same constants;
* `c12_prop97_regular_and_normalized_error`: with the published corrected
  Proposition 12.3 (`largeRoot_actualLargeRootProducer`), Proposition 9.7 at
  the standard caps `fParameters ℓ` for the regular family, together with the
  normalized `F^err` producer, for one constant tuple and one threshold.

Nonclaims: Proposition 9.7 at the Chapter 15 caps (`section15Caps`) and the
Section 9.2 consumers are outside this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale

noncomputable section

/-- **Reduction 1 closed**: the complementary small-root producer for one
common constant tuple and one positive threshold. -/
theorem c12_reduction_one_complementary (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      constants.cTwelve ≤ constants.cStar * constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ComplementarySmallRootProducer d L Gamma constants epsilonZero := by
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
  have caseB := c12_recLarge_caseB_producer constants numeric (by rw [caseBase]; norm_num)
    fiveDebt 1
  obtain ⟨epsilonZero, positive, small, complementary⟩ := c12_global_complementary_of_caseB
    constants numeric fiveThin caseBase fivePayment tenPayment thirteenPayment gammaPayment
    rootPayment gainPayment fiveDebt 1 one_pos caseB
  have twelvePositive : 0 < constants.cTwelve := constants.cTwelve_pos
  have relation : constants.cTwelve ≤ constants.cStar * constants.cThirteen := by
    have threePower : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    have enlarge : constants.cTwelve ≤ 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve := by
      nlinarith only [threePower, twelvePositive]
    have thirteen := enlarge.trans largeRootGain
    have starOne := constants.cStar_one
    have thirteenPositive : 0 < constants.cThirteen := constants.cThirteen_pos
    nlinarith only [thirteen, starOne, thirteenPositive]
  exact ⟨q97ActualSomeBranchwiseCaseConstants constants,
    q97_actual_some_branchwise_case_constants_fixed_base constants caseBase, directGain, relation,
    largeRootGain, epsilonZero, positive, small, complementary⟩

/-- **The normalized-error producer of the `F^err` finale** for the same
constants, from Reduction 1 and GAIN's gain-dominant producer. -/
theorem c12_reduction_one_normalized_error (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ActualNormalizedErrorProducer d L Gamma constants.toConstants epsilonZero := by
  obtain ⟨constants, caseBase, thirteen, relation, _largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary d L Gamma dimension positiveLayers
  obtain ⟨epsilonOne, onePositive, oneLe, producer⟩ := actualNormalizedErrorProducer_of_complementary
    d L Gamma dimension constants (by rw [caseBase]; norm_num) relation thirteen epsilonZero positive
    complementary
  exact ⟨constants, caseBase, epsilonOne, onePositive, oneLe.trans small, producer⟩

/-- **Proposition 9.7 at the standard caps for the regular family, with the
normalized `F^err` producer**, for one constant tuple and one threshold: the
small-root range from Reduction 1 and GAIN's gain-dominant producer, the
large-root range from the published corrected Proposition 12.3. -/
theorem c12_prop97_regular_and_normalized_error (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (positiveLayers : 0 < L) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        (∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
            QualifiedMember (parameters.fParameters ell) .regular source →
            ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
              ActualInputAligned parameters input → Nonempty (Output constants.toConstants input)) ∧
        ActualNormalizedErrorProducer d L Gamma constants.toConstants epsilonZero := by
  obtain ⟨constants, caseBase, thirteen, relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary d L Gamma dimension positiveLayers
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := smallRootProducer_of_complementary d L
    Gamma dimension constants thirteen epsilonZero positive complementary
  have regularSmall := regularSmallRoot_of_smallRoot d L Gamma constants epsilonOne smallRoot
  have large := Proposition97LargeRoot.largeRoot_actualLargeRootProducer d L Gamma constants hbase
    largeRootGain epsilonOne
  refine ⟨constants, caseBase, epsilonOne, onePositive, oneLe.trans small, ?_,
    actualNormalizedErrorProducer_of_smallRoot d L Gamma constants hbase relation epsilonOne
      smallRoot⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
  by_cases range : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)
  · exact regularSmall parameters compatible sameL sameGamma epsilonSmall ell source member range
      input aligned
  · exact large parameters compatible sameL sameGamma epsilonSmall ell .regular source member
      (le_of_not_gt range) input aligned

end

end Boltzmann.HardSphere.Proposition97Qualified
