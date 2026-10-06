module

public import Boltzmann.Estimates.Prop97ActualRecSmallSelectedCommonOutput
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerSmallBottomChoiceTwoOutput
public import Boltzmann.Estimates.Prop97ActualRecLargeUpperRefinement
public import Boltzmann.Estimates.Prop97C12RhoReduction
public import Boltzmann.Estimates.Prop97ErrorFinaleGainDominant

/-!
# Reduction 1 up to Case B of Proposition 12.11

Locked arXiv:2408.07818v3, Reduction 1 (printed p. 135), Proposition 12.11
(printed pp. 140-142) and the `F^err` finale target
`ComplementarySmallRootProducer` (sources with fewer than `8 ρ` gain ends,
in the small-root range).

On the complementary range the source either has few recollisions
(`R ≤ C10⁻¹ ρ`), handled by the published recollision-small producer
`actual_selected_all_layer_half_output_uniform_of_source_clauses`, or many.
For many recollisions the published upper-only prefix
`q97_actual_recLarge_upper_refinement_source` selects the layer `ℓ1` of
(12.15) and its actual prefix; then either the cyclic components of `ℓ1` are
few (Case A, the published Choice 2 output, here read from the shared
small-root package) or many (Case B).

* `C12RecLargeCaseBProducer`: the Case B target, stated on the same selected
  layer, prefix and thin refinement.  It is a named premise here, not proved.
* `c12_recLarge_output_of_caseB`: the recollision-large branch from Case A
  and the Case B premise.
* `c12_global_complementary_of_caseB`: one common constant tuple and one
  threshold for both branches give `ComplementarySmallRootProducer` with the
  branchwise case constants.

The two branches are a decidable split on the source; no Reduction 1
hypothesis (every `{33A}` piece good) is used.

## Nonclaims

Case B of Proposition 12.11 is not proved here; Reduction 1 is closed only
when `C12RecLargeCaseBProducer` is produced for the same constants.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale

noncomputable section

/-- **The Case B target of Proposition 12.11** on the actual upper-only prefix
of the recollision-large branch: the selected layer `one` of (12.15), its
prefix `N` and thin refinement, with many cyclic components at the bottom
(`C5⁻¹ R_{ℓ1} ≤ N_{(ℓ1,0)}`).  A named premise; not proved here. -/
def C12RecLargeCaseBProducer (d L Gamma : ℕ) (K : LayerSelectionConstants)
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
          Nonempty (Output constants.toConstants input)

/-- A splitting datum carrying only the given scale; every other field is the
trivial one.  It is used only to read a producer quantified over all data. -/
private def scaleSplittingData (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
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

/-- **The recollision-large branch from Case A and the Case B premise.**  The
upper-only prefix selects `ℓ1` once; the bottom component count decides
between the published Case A output and the Case B premise. -/
theorem c12_recLarge_output_of_caseB
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (caseBaseTwo : 2 ≤ constants.caseBase)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cFive)
    (epsilonB : ℝ) (caseB : C12RecLargeCaseBProducer d L Gamma K constants epsilonB) :
    ∀ physical : Proposition325Parameters,
      physical.DimensionCompatible d → physical.L = L → physical.Gamma = Gamma →
      physical.epsilon < epsilonB →
      ∀ (ell : PositiveCumulantLayerIndex physical.L) (source : InitialGainMolecule),
        SmallRootClauses (physical.fParameters ell) source →
        (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
        source.gain.ends.card < 8 * source.molecule.definition71Rho →
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) <
          (layerSelectionTotalRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation : ℝ) →
        ∀ (family : Family) (input : QualifiedSourceInput source family d physical.epsilon),
          Nonempty (Output constants.toConstants input) := by
  intro physical compatible sameL sameGamma small ell source clauses rootSmall gainSmall
    recLarge family input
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
      (not_le.mpr recLarge)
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
    exact rootSmall
  by_cases smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * C12ChoiceTwo.layerR source one
  · exact c12_recLarge_same_owner_small_bottom_choice_two_output_of_facts ell source N trace
      clauses.lowest clauses.highest clauses.lifespans clauses.carrier clauses.clauseB
      clauses.forests clauses.noTwo input one K cEight constants caseBaseTwo numeric.eightTwo
      numeric.sixGrowth numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower
      fiveDebt numeric.rootConstants numeric.thirteen gainSmall rootLines oneLower tail indices
      actual smallBottom
  · exact caseB physical compatible rfl rfl small ell source clauses rootSmall gainSmall one N
      trace indices actual oneLower tail (le_of_not_gt smallBottom) family input

/-- **Reduction 1 up to Case B.**  One common constant tuple and one threshold
serve both branches of the complementary small-root range: the
recollision-small producer and the recollision-large branch.  The outputs
use the branchwise case constants of the recollision-small producer. -/
theorem c12_global_complementary_of_caseB
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (fiveThin : 2 * K.cFive⁻¹ ≤ 1)
    (caseBase : constants.caseBase = (268435456 : ℝ))
    (fivePayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive)
    (tenPayment : 1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen)
    (thirteenPayment : 5760 * cEight ≤ upsilon d * constants.cThirteen)
    (gammaPayment : 4 * ((d : ℝ) + upsilon d / 2) * cEight *
      (2 * (Gamma : ℝ) + 5) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cTen)
    (rootPayment : 72 * ((d : ℝ) + upsilon d / 2) * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cTwelve)
    (gainPayment : 18 * cEight ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * constants.cThirteen)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cFive)
    (epsilonB : ℝ) (positiveB : 0 < epsilonB)
    (caseB : C12RecLargeCaseBProducer d L Gamma K constants epsilonB) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
      ComplementarySmallRootProducer d L Gamma
        (q97ActualSomeBranchwiseCaseConstants constants) epsilonZero := by
  obtain ⟨epsilonSmall, smallPositive, smallOne, recSmallProducer⟩ :=
    actual_selected_all_layer_half_output_uniform_of_source_clauses constants numeric fiveThin
      caseBase fivePayment tenPayment thirteenPayment gammaPayment rootPayment gainPayment
  have caseBaseTwo : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  refine ⟨min epsilonSmall epsilonB, lt_min smallPositive positiveB,
    (min_le_left _ _).trans smallOne, ?_⟩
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
    obtain ⟨output, _lowerNoWeak⟩ := outputs
      (scaleSplittingData source.molecule.data.incidence d physical.epsilon
        physical.epsilon_positive) rfl
    exact ⟨output⟩
  · obtain ⟨output⟩ := c12_recLarge_output_of_caseB constants numeric caseBaseTwo fiveDebt
      epsilonB caseB physical compatible sameL sameGamma (small.trans_le (min_le_right _ _))
      ell source clauses rootSmall' gainSmall (lt_of_not_ge recSmall) .regular input
    exact ⟨q97ActualSomeCommonBaseOutput constants output⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
