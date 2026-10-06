module

public import Boltzmann.Estimates.Prop97ActualHalfNoneFullProfileOutput
public import Boltzmann.Estimates.Prop97ActualFullProfileRootPaidConstants
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStoppingSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflectionSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# The actual recollision-small branch with one common constant tuple

The common constant chooser `half_common_full_profile_root_paid_constants` runs once,
before epsilon is fixed, and its full numerical packet is returned unchanged, so the
separate recollision-large consumer can read the same tuple. The same values give the
selected-half numeric record, which feeds the combined NONE/SOME producer
`actual_selected_all_layer_half_output_uniform_of_source_clauses`; its Output uses the
branchwise case constants `q97ActualSomeBranchwiseCaseConstants`.
No source, Output, count or geometry producer is taken as an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Fix the common constant tuple before epsilon. Then, on the recollision-small
branch of Reduction 1 (small root, not gain-dominant, total recollision number at most
`C10⁻¹ ρ`), one actual half packet is selected, and for every splitting datum carrying
the source epsilon there is an Output with the branchwise case constants satisfying
`LowerNoWeakExport`. The recollision-large branch is not asserted here. -/
theorem actual_recSmall_selected_common_half_output_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    let theta : ℝ := upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    let alpha : ℝ := theta / (160 * (L : ℝ))
    let delta : ℝ := (d : ℝ) + upsilon d / 2
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ)
        (constants : CombinationConstants),
      (
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      K.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧
      32 ≤ K.cSix ∧
      3 ≤ K.cSeven ∧
      4 ≤ K.cTen ∧
      2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧
      K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧
      8 * delta ≤ alpha * K.cFive ∧
      4 * delta * cEight ≤ alpha * K.cTen ∧
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar ∧
      18 * cEight ≤ alpha * constants.cThirteen ∧
      4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      72 * delta * cEight ≤ alpha * constants.cTwelve ∧
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters) (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
        (_clauses : Boltzmann.HardSphere.Proposition97ErrorFinale.SmallRootClauses
          (parameters.fParameters ell) source)
        (_rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
        (_recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) ≤
            K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
        (family : Family) (input : QualifiedSourceInput source family d parameters.epsilon),
        ∃ _packet : q97ActualSelectedAllLayerHalfPacket parameters source K cEight,
          ∀ (D : source.molecule.data.incidence.SplittingData d)
            (_originalEpsilon : D.eps = parameters.epsilon),
            ∃ output : Output (q97ActualSomeBranchwiseCaseConstants constants).toConstants input,
              Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  intro theta alpha delta B
  have chosen := half_common_full_profile_root_paid_constants d L Gamma dimension positiveLayers
  dsimp only at chosen
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, fields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment⟩ := chosen
  have originalFields := fields
  obtain ⟨_threeEq, _fourEq, _fiveEq, _large, fiveTwo, _six, _seven, _ten, _eightTwo,
    _fiveThin, _sixGrowth, _sevenGrowth, _hierarchy, _fiveEight, _scale,
    _tenEq, _twelveEq, _weakThin, fivePayment, tenPayment, _top, _strongThin⟩ := fields
  have fiveThin : 2 * K.cFive⁻¹ ≤ 1 := by
    have inverse := inv_anti₀ (by norm_num : (0 : ℝ) < 2) fiveTwo
    norm_num at inverse
    linarith
  have numeric := q97_actual_some_selected_half_numeric_of_common_powers dimension constants
    originalFields rootConstants largeRootGain casePayment
  have produced := actual_selected_all_layer_half_output_uniform_of_source_clauses
    constants numeric fiveThin caseBase fivePayment tenPayment halfGain gammaPayment rootPayment fullGain
  exact ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootConstants, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment, produced⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
