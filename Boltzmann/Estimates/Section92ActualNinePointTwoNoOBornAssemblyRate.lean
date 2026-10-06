module

public import Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly
public import Boltzmann.Estimates.Prop97NoOBornExport

/-!
# The Section 9.2 rate and Theorem 1 from the Outputs without O-born empty ends

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85), the proof of Proposition 6.2
assuming Proposition 9.7 with (9.51)–(9.53) (pp. 84–85), the per-leaf (9.81), the paragraph after
it and Part 6 (p. 90), and Definition 12.8(1) (the separating deletions, pp. 137–138).

The twin Proposition 9.7 export `Proposition97Qualified.NoOBorn.c12_prop97_export`
(`Prop97NoOBornExport`) has the statement of the published
`Proposition97Qualified.c12_prop97_export` (one constant tuple, one threshold, both families) with
the trace conjunct
`∀ β, (output.word.trace β).SplicesNoEmptyEnd` added to each Output. The leaf-sum producer of
Section 9.2 is therefore only needed on those Outputs
(`UniformActualCandidateLeafSumProducerBoundedDeficitNB`,
`Section92ActualNinePointTwoNoOBornAssembly`).

## What is proved

* `uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficitNB`: the NB
  leaf-sum producer yields the SAME published head
  `UniformActualImageCandidateRateProducerScaledPositive` (the proof of
  `uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficit`, with the twin
  export in place of `c12_prop97_export`; the same class-rate constants
  `leafSumClassRates C (2K) C* C13 D`).
* `theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducersNB`:
  Theorem 1 from the NB leaf-sum producer and the two other named producers.
* `theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputsNB`: Theorem 1 from the
  NB named inputs (`NinePointTwoPerLeafInputsBoundedDeficitNB`) and the two other named
  producers (the covered Through producer of Proposition 6.1 and Proposition 6.3).

## Nonclaims

None of the named inputs (`CappedLeafSumDeficitInputNB`, the (9.54) counts, the covered Through
producer, the Proposition 6.3 producer) is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualCandidateLeafSum Section92ActualNinePointTwoAssembly
open Section92ActualLinkDeficitAbsorptionB
open Section92ActualNinePointTwoDeficitAssembly
open scoped ENNReal BigOperators

noncomputable section

section Producers

open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
open Section92DiscreteInterpolation Section92WholeRateNumericAbsorption

/-- **The NB leaf-sum producer yields the scaled rooted per-candidate rates at the positive root
sets**, the published head `UniformActualImageCandidateRateProducerScaledPositive`. The proof of
`uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficit`, the Outputs
taken from the twin Proposition 9.7 export `Proposition97Qualified.NoOBorn.c12_prop97_export`,
whose trace conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd` is the extra premise of the
NB heads: given the datum, `C' = 2^36 · C`; given the layer count, the twin's export constants,
the producer's `K` at `cStarBound = C*`, `D = ⌈C*⌉` and the class-rate family
`leafSumClassRates C (2K) C* C13 D`; given the payment width, the minimum of the leaf-sum
threshold, the deficit absorption threshold and half the export threshold. -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficitNB
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (leafSum : UniformActualCandidateLeafSumProducerBoundedDeficitNB d Gamma hd) :
    UniformActualImageCandidateRateProducerScaledPositive d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    leafSum T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨68719476736 * C, mul_pos (by norm_num) positiveC, ?_⟩
  intro L positiveL
  obtain ⟨outputConstants, caseBase, epsilonExport, exportPositive, _exportSmall,
    regularExport, errorExport⟩ :=
    Proposition97Qualified.NoOBorn.c12_prop97_export d L Gamma hd positiveL
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL outputConstants.cStar
  obtain ⟨D, payment⟩ := exists_nat_ge outputConstants.cStar
  have cStarNonnegative : 0 ≤ outputConstants.cStar :=
    zero_le_one.trans outputConstants.cStar_one
  have doubleNonnegative : 0 ≤ 2 * K := by linarith
  refine ⟨leafSumClassRates C (2 * K) outputConstants.cStar outputConstants.cThirteen D positiveC
    doubleNonnegative cStarNonnegative outputConstants.cThirteen_pos, rfl, ?_⟩
  intro Delta deltaPositive deltaSmall
  obtain ⟨epsilonLeaf, leafPositive, leafRates⟩ := perWidth Delta deltaPositive deltaSmall
  obtain ⟨epsilonNumeric, numericPositive, _numericSmall, absorb⟩ :=
    exists_numericAbsorptionDeficit d K nonnegativeK
  refine ⟨min epsilonLeaf (min epsilonNumeric (epsilonExport / 2)),
    lt_min leafPositive (lt_min numericPositive (half_pos exportPositive)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  have smallLeaf : parameters.epsilon ≤ epsilonLeaf := small.trans (min_le_left _ _)
  have smallNumeric : parameters.epsilon ≤ epsilonNumeric :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallExport : parameters.epsilon < epsilonExport :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self exportPositive)
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have sameC : (leafSumClassRates C (2 * K) outputConstants.cStar outputConstants.cThirteen D
      positiveC doubleNonnegative cStarNonnegative outputConstants.cThirteen_pos).C =
        outputConstants.caseBase * C := by
    show (68719476736 : ℝ) * C = outputConstants.caseBase * C
    rw [caseBase]
  have deltaSmallOne : Delta ≤ 1 := deltaSmall.le
  obtain ⟨regularLeaf, laterLeaf, firstLeaf⟩ :=
    leafRates parameters compatible sameL sameGamma smallLeaf logSmall widthBound gridBound two
      f0 finite q regularity solution maxwellian standing convention ell coveredBefore
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member
    obtain ⟨output, exported, traces⟩ :=
      regularExport parameters compatible sameL sameGamma smallExport ell
        (actualRegularImageCandidate cap target candidate) member
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
        (actualRegularImageCandidateInput_aligned cap hd two f0 finite convention target
          candidate)
    have rootEq := actualRegularImageCandidate_rootCard cap target candidate
    have profileEq := actualRegularImageCandidate_profile cap target candidate
    have atomEq :
        (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount =
        (regularImageProfile cap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (actualRegularImageCandidate cap target candidate).definition71Rho =
        (regularImageProfile cap target).2 := congrArg Prod.snd profileEq
    have rhoPositive : 0 < (actualRegularImageCandidate cap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho (actualRegularImageCandidate cap target candidate)
      rw [rootEq] at bound
      exact lt_of_lt_of_le nonempty.card_pos bound
    obtain ⟨unpaid, sides, leafBound⟩ := regularLeaf H nonempty cap target candidate member
      outputConstants.toConstants output exported traces
    have paid := rooted_le_of_regularOutput_deficit hd output absorb _ sameC rfl rfl
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro later compatible' s positiveS rootCap target candidate member
    obtain ⟨output, exported, traces⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (laterErrorImageCandidate hd later compatible' rootCap target candidate) member
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
          target candidate) rfl
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (laterErrorImageCandidate hd later compatible' rootCap target candidate) s roots
    have atomEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.atomCount =
          (errorImageProfile later hd compatible' rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho = (errorImageProfile later hd compatible' rootCap target).2 :=
      congrArg Prod.snd profileEq
    have rhoPositive : 0 < (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      rw [rootEq] at bound
      omega
    obtain ⟨unpaid, sides, leafBound⟩ := laterLeaf later compatible' s positiveS rootCap target
      candidate member outputConstants.toConstants le_rfl output exported traces
    have paid :=
      Section92ActualNinePointTwoDeficitAssembly.rooted_le_of_normalizedErrorOutput_deficit
      hd output absorb _ D sameC rfl rfl rfl
      payment parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro first s positiveS rootCap target candidate member
    obtain ⟨output, exported, traces⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (firstErrorImageCandidate first rootCap target candidate) member
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate) rfl
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (firstErrorImageCandidate first rootCap target candidate) s roots
    have atomEq : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.atomCount =
          (firstErrorAttainedProfile first rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (firstErrorImageCandidate first rootCap target candidate).definition71Rho =
        (firstErrorAttainedProfile first rootCap target).2 := congrArg Prod.snd profileEq
    have rhoPositive :
        0 < (firstErrorImageCandidate first rootCap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (firstErrorImageCandidate first rootCap target candidate)
      rw [rootEq] at bound
      omega
    obtain ⟨unpaid, sides, leafBound⟩ := firstLeaf first s positiveS rootCap target candidate
      member outputConstants.toConstants le_rfl output exported traces
    have paid :=
      Section92ActualNinePointTwoDeficitAssembly.rooted_le_of_normalizedErrorOutput_deficit
      hd output absorb _ D sameC rfl rfl rfl
      payment parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive unpaid (fun leaf => (sides leaf).1) (fun leaf => (sides leaf).2) _
      leafBound
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid

/-- **Theorem 1 from the NB leaf-sum producer and the two other named producers.** -/
theorem theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducersNB
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (leafSum : UniformActualCandidateLeafSumProducerBoundedDeficitNB d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers d Gamma hd positiveGamma
    (uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficitNB d Gamma hd
      leafSum)
    coveredThrough proposition63

/-- **Theorem 1 from the named Section 9.2 per-leaf inputs with deficits on the Outputs without
O-born empty ends** (`NinePointTwoPerLeafInputsBoundedDeficitNB`: the sector bound
`CappedLeafSumDeficitInputNB` and the (9.54) counts) and the two other named producers: the named
producers of `theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputs`, with the
sector input restricted to the Outputs without O-born empty ends; the Proposition 9.7 Outputs come
from the twin export, which carries that restriction. -/
theorem theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputsNB
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (inputs : NinePointTwoPerLeafInputsBoundedDeficitNB d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducersNB d Gamma hd
    positiveGamma
    (uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_inputs d Gamma hd inputs)
    coveredThrough proposition63

end Producers

end

end Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly
