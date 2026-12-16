module

public import Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly
public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds

/-!
# The final Section 9.2 assembly on the Outputs without O-born empty ends

Locked arXiv:2408.07818v3: Definition 3.10(1) / Definition 8.1(1) (deleting an O-atom, printed
pp. 28, 67), Definition 12.8(1) (the separating deletions of the layer refining, pp. 137–138),
Proposition 9.7 (pp. 84–85), the per-sector bound (9.75), its combination (9.80) and the per-leaf
(9.81) with the paragraph after it and Part 6 (pp. 89–90).

The per-leaf consumer of Section 9.2 integrates the coordinates of the empty ends of a leaf
target first. It can only do so when no deletion of the Output's word turns a strand into an
empty end (an "O-born" empty end carries the deleted clock through the restored observable);
this is `Section92ActualOBornEmptyEnds.NoOBornEmptyEndCore`, which follows from the trace
conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd`. The deletions of the paper
(Definition 12.8(1)) never create such an end, and the twin Proposition 9.7 export
(`Proposition97Qualified.NoOBorn`) carries the conjunct. This module restates the final assembly
with deficits (`Section92ActualNinePointTwoDeficitAssembly`) for those Outputs only.

## What is proved

* `CappedLeafSumDeficitAtNB`, `CappedLeafSumDeficitInputNB`: `CappedLeafSumDeficitAt` /
  `CappedLeafSumDeficitInput` with the same quantifiers, in the same order, and the same
  constants, with the one extra premise `NoOBornEmptyEndCore output` right after
  `ThirtyThreeBSeparatedOnRestrictionCore output`.
  `cappedLeafSumDeficitInputNB_of_cappedLeafSumDeficitInput`: the unrestricted input is
  stronger (the premise is dropped).
* `normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB`: the leaf sum of deficit
  scalars of one source from `CappedLeafSumDeficitAtNB`, for an Output without O-born empty
  ends (the proof of `normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt`).
* `RegularCandidateLeafSumDeficitNB`, `LaterErrorCandidateLeafSumDeficitOnNB`,
  `FirstErrorCandidateLeafSumDeficitOnNB`: the three deficit candidate heads, quantified only
  over the Outputs which carry, after the lower no-weak export, the trace conjunct
  `∀ β, (output.word.trace β).SplicesNoEmptyEnd` (the form of the twin export);
  `candidateLeafSumsDeficitNB_of_capped` produces them.
* `UniformActualCandidateLeafSumProducerBoundedDeficitNB` (the quantifier order of
  `UniformActualCandidateLeafSumProducerBoundedDeficit`),
  `NinePointTwoPerLeafInputsBoundedDeficitNB` and
  `uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_inputs`;
  `ninePointTwoPerLeafInputsBoundedDeficitNB_of_deficit`: the unrestricted inputs are NB inputs.

## Nonclaims

None of the named inputs (`CappedLeafSumDeficitInputNB`, the (9.54) counts) is proved here, and
no Proposition 9.7 Output is produced here.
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
open Section92ActualNinePointTwoDeficitAssembly Section92ActualOBornEmptyEnds
open scoped ENNReal BigOperators

noncomputable section

/-! ## The named sector input with deficits on the Outputs without O-born empty ends -/

section Inputs

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualWordComponentFactorB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- `CappedLeafSumDeficitAt` on the Outputs without O-born empty ends: exactly
`CappedLeafSumDeficitAt` (same quantifiers, same order, same constants), with the extra premise
`NoOBornEmptyEndCore output` (no deletion prefix of the word splices an empty end) right after
`ThirtyThreeBSeparatedOnRestrictionCore output`. -/
def CappedLeafSumDeficitAtNB (d Gamma : ℕ) (hd : 2 ≤ d) (beta Bq C₀ : ℝ) (layers C954 : ℕ)
    (Cv K₀ : ℝ) (Delta : PositiveLayerWidth) (epsilon0 : ℝ) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d → p.L = layers →
    p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
    (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| → p.tau.1 ≤ Delta.1 →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L),
    (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
    1 ≤ source.definition71Rho →
  ∀ (output : PerLeafCore constants input)
    (_noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    ThirtyThreeBSeparatedOnRestrictionCore output →
    NoOBornEmptyEndCore output →
    (∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf) →
  ∀ (q : TimeDependentDensity d) (ell : ℕ)
    (_before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
    (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
    (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
  ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
  ∃ unpaid : Leaf output.word → ℕ,
    (∀ leaf : Leaf output.word, 2 * unpaid leaf ≤ goodCount input output.word leaf ∧
      2 * unpaid leaf ≤ source.definition71Rho) ∧
  ∀ (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        p.epsilon) *
      ∫⁻ state, cappedPayload p hd two f0 finite input X Cv beta state
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
    ∑ leaf : Leaf output.word, ENNReal.ofReal
      (|Real.log p.epsilon| ^ (K₀ *
          ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
        p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) - (unpaid leaf : ℝ)) -
          ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
        (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
        ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)

/-- **Named input (i) with deficits on the Outputs without O-born empty ends.** The quantifiers
and constants of `CappedLeafSumDeficitInput`, with `CappedLeafSumDeficitAtNB` at the end. -/
def CappedLeafSumDeficitInputNB (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (beta Bq : ℝ), 0 < beta → 0 ≤ Bq →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (layers C954 : ℕ) (Cv : ℝ), 1 ≤ Cv →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Delta : PositiveLayerWidth), (Delta.1 : ℝ) < 1 →
        ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          CappedLeafSumDeficitAtNB d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0

/-- The threshold form without the restriction gives the restricted one (the premise is
dropped). -/
theorem cappedLeafSumDeficitAtNB_of_cappedLeafSumDeficitAt {d Gamma : ℕ} {hd : 2 ≤ d}
    {beta Bq C₀ : ℝ} {layers C954 : ℕ} {Cv K₀ : ℝ} {Delta : PositiveLayerWidth} {epsilon0 : ℝ}
    (cappedAt : CappedLeafSumDeficitAt d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0) :
    CappedLeafSumDeficitAtNB d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilon0 := by
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated _noOBorn count954
  exact cappedAt p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source
    constants input capLayer member tau_same density_same rhoOne output noTwo separated count954

/-- **The unrestricted input gives the input on the Outputs without O-born empty ends** (a
trivial weakening: the premise `NoOBornEmptyEndCore output` is dropped). -/
theorem cappedLeafSumDeficitInputNB_of_cappedLeafSumDeficitInput (d Gamma : ℕ) (hd : 2 ≤ d)
    (sector : CappedLeafSumDeficitInput d Gamma hd) : CappedLeafSumDeficitInputNB d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  obtain ⟨C₀, C₀Positive, perLayers⟩ := sector beta Bq betaPositive BqNonnegative
  refine ⟨C₀, C₀Positive, fun layers C954 Cv CvOne => ?_⟩
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers layers C954 Cv CvOne
  refine ⟨K₀, K₀Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilon0, positive0, cappedAt⟩ := perWidth Delta DeltaSmall
  exact ⟨epsilon0, positive0, cappedLeafSumDeficitAtNB_of_cappedLeafSumDeficitAt cappedAt⟩

end Inputs

/-! ## The leaf sum of one source without O-born empty ends -/

section SourceSum

open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation

/-- **The (9.81) leaf sum with deficits of one source without O-born empty ends**: the proof of
`normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAt` from `CappedLeafSumDeficitAtNB`,
the Output carrying `NoOBornEmptyEndCore`. -/
theorem normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB {d Gamma : ℕ}
    (hd : 2 ≤ d)
    {beta Bq C₀ : ℝ} {layers C954 : ℕ} {Cv K₀ : ℝ} {Delta : PositiveLayerWidth} {epsilonC : ℝ}
    (cappedAt : CappedLeafSumDeficitAtNB d Gamma hd beta Bq C₀ layers C954 Cv K₀ Delta epsilonC)
    (reserve : ℝ) (betaPositive : 0 < beta) (reservePositive : 0 < reserve)
    (reserveUpper : reserve ≤ 1) (reserveRoom : 5 * reserve ≤ beta)
    (capRoom : ((velocityTailSizeExponent d layers : ℕ) : ℝ) + 2 ≤ 2 * Cv)
    (BqNonnegative : 0 ≤ Bq) (C₀Positive : 0 < C₀) (K₀Nonnegative : 0 ≤ K₀)
    (p : Proposition325Parameters) (dimensionEq : p.scaleDimension = d)
    (layersEq : p.L = layers) (GammaEq : p.Gamma = Gamma)
    (small : p.epsilon ≤ min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * (Delta.1 : ℝ))))))
    (logSmall : (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon|) (tauRange : p.tau.1 ≤ Delta.1)
    (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer))
    (tau_same : input.tau = p.tau)
    (density_same : input.fA = actualMeasurableLayerApproximation p hd two f0 finite)
    (rhoOne : 1 ≤ source.definition71Rho)
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (noOBorn : NoOBornEmptyEndCore output)
    (count954 : ∀ leaf : Leaf output.word, Eq954LeafCountBoundCore C954 output leaf)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ)
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization) :
    ∃ unpaid : Leaf output.word → ℕ,
      (∀ leaf : Leaf output.word, 2 * unpaid leaf ≤ goodCount input output.word leaf ∧
        2 * unpaid leaf ≤ source.definition71Rho) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
          p.epsilon) *
        ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon ≤
      ∑ leaf : Leaf output.word, ENNReal.ofReal (leafScalarDeficit d p.epsilon
        (C₀ * dyadicFactor d reserve) (K₀ + 2 * (C954 : ℝ) + 1) (Delta.1 : ℝ)
        source.molecule.data.incidence.atomCount source.definition71Rho
        (goodCount input output.word leaf) (badCount output.word leaf) (unpaid leaf)) := by
  have epsilonPositive := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallDyadic : p.epsilon ≤ Real.exp (-max 1 (endDyadicConstant d reserve).toReal) :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallTail := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have dyadicSmall : max 1 (endDyadicConstant d reserve).toReal ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (zero_le_one.trans (le_max_left _ _)) smallDyadic
  have GammaNonnegative : (0 : ℝ) ≤ p.Gamma := Nat.cast_nonneg _
  have logTwo : 2 ≤ |Real.log p.epsilon| := by linarith
  have smallGamma : p.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) := by
    apply le_exp_neg_of_le_abs_log epsilonPositive p.epsilon_lt_one
    rw [← GammaEq]
    exact logSmall
  have lines := lineCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  have atoms := atomCount_cast_le_log_pow p hd dimensionEq layersEq GammaEq smallGamma
    source capLayer member
  obtain ⟨unpaid, sides, capped⟩ := cappedAt p dimensionEq layersEq GammaEq smallC logSmall
    tauRange two f0 finite source constants input capLayer member tau_same density_same rhoOne
    output noTwo separated noOBorn count954 q ell before highest T horizon solutionBound schedule
  exact ⟨unpaid, sides, normalized_originalPlus_le_leafScalarDeficit_sum_of_capped p hd two f0
    finite input tau_same density_same Cv beta reserve
    ((velocityTailSizeExponent d layers : ℕ) : ℝ) Bq C₀ K₀ (Delta.1 : ℝ) C954 betaPositive
    reservePositive reserveUpper reserveRoom capRoom BqNonnegative C₀Positive K₀Nonnegative
    Delta.2 q ell before highest T horizon solutionBound logTwo dyadicSmall smallTail lines atoms
    rhoOne output (fun leaf => (count954 leaf).emptyEnd_le) schedule unpaid capped⟩

end SourceSum

/-! ## The per-candidate leaf sums with deficits on the Outputs without O-born empty ends -/

section CandidateHeads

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
open MixedFixedRootComposition.Blocks

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- `RegularCandidateLeafSumDeficit` on the Outputs without O-born empty ends: only the Outputs
with the lower no-weak export and the trace conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd`
(the form of the twin Proposition 9.7 export) are quantified. -/
def RegularCandidateLeafSumDeficitNB (C K Delta : ℝ) : Prop :=
  ∀ (H : Finset ℕ), H.Nonempty → ∀ (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants)
      (output : Proposition97Qualified.Output outputConstants
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)),
      MixedFixedRootComposition.Blocks.LowerNoWeakExport output →
      (∀ β, (output.word.trace β).SplicesNoEmptyEnd) →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
              output.word leaf ∧
            2 * unpaid leaf ≤ (actualRegularImageCandidate cap target candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule (fullSourceImageRepresentative cap target).1)
            (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
            ((actualRegularImageCandidateInput cap hd two f0 finite convention target
              candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount
              (actualRegularImageCandidate cap target candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (actualRegularImageCandidateInput cap hd two f0 finite convention target
                  candidate)
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

/-- `LaterErrorCandidateLeafSumDeficitOn` on the Outputs without O-born empty ends. -/
def LaterErrorCandidateLeafSumDeficitOnNB (admissible : Constants → Prop) (C K Delta : ℝ) :
    Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      (∀ β, (output.word.trace β).SplicesNoEmptyEnd) →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).toQualifiedSourceInput
              output.word leaf ∧
            2 * unpaid leaf ≤ (laterErrorImageCandidate hd later compatible rootCap target
              candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule
              (errorSourceImageRepresentative later hd compatible rootCap target).1)
            (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
              target)
            ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
              target candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (laterErrorImageCandidate hd later compatible rootCap target
                candidate).molecule.data.incidence.atomCount
              (laterErrorImageCandidate hd later compatible rootCap target
                candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (laterErrorImageCandidateInput hd two f0 finite convention later compatible
                  rootCap target candidate).toQualifiedSourceInput
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

/-- `FirstErrorCandidateLeafSumDeficitOn` on the Outputs without O-born empty ends. -/
def FirstErrorCandidateLeafSumDeficitOnNB (admissible : Constants → Prop) (C K Delta : ℝ) :
    Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants), admissible outputConstants →
    ∀ (output : Proposition97NormalizedError.Output outputConstants
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      (∀ β, (output.word.trace β).SplicesNoEmptyEnd) →
      ∃ unpaid : Proposition97Qualified.Leaf output.word → ℕ,
        (∀ leaf : Proposition97Qualified.Leaf output.word,
          2 * unpaid leaf ≤ Proposition97Qualified.goodCount
              (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).toQualifiedSourceInput
              output.word leaf ∧
            2 * unpaid leaf ≤
              (firstErrorImageCandidate first rootCap target candidate).definition71Rho) ∧
        candidateOriginalPlusIntegral
            (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
            (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
              InitialLinkBoundaryConvention.near target)
            ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
              candidate).originalPlusQ) ≤
          ∑ leaf : Proposition97Qualified.Leaf output.word,
            ENNReal.ofReal (leafScalarDeficit d parameters.epsilon C K Delta
              (firstErrorImageCandidate first rootCap target
                candidate).molecule.data.incidence.atomCount
              (firstErrorImageCandidate first rootCap target candidate).definition71Rho
              (Proposition97Qualified.goodCount
                (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                  candidate).toQualifiedSourceInput
                output.word leaf)
              (Proposition97Qualified.badCount output.word leaf) (unpaid leaf))

end CandidateHeads

section Production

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
open MixedFixedRootComposition.Blocks
open Section92ActualCoveredWordVelocityTailB Section92ActualCoveredWordFullAssemblyB

/-- **The per-candidate leaf sums with deficits on the Outputs without O-born empty ends** (the
proof of `candidateLeafSumsDeficit_of_capped`, the constants and thresholds unchanged): at every
actual candidate and every Output with the export and the trace conjunct, the per-leaf
hypothesis `NoOBornEmptyEndCore` of its per-leaf core is the trace conjunct
(`noOBornEmptyEndCore_of_traces`), and
`normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB` gives the deficit leaf sum. -/
theorem candidateLeafSumsDeficitNB_of_capped (d Gamma : ℕ) (hd : 2 ≤ d)
    (sector : CappedLeafSumDeficitInputNB d Gamma hd) :
    ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ (C954 : ℕ) (admissible : Constants → Prop),
        Eq954RegularInput d C954 → Eq954ErrorInputOn d admissible C954 →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ Delta : ℝ, 0 < Delta → Delta < 1 →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
          ∀ (parameters : Proposition325Parameters),
            parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
            parameters.epsilon ≤ epsilon0 →
            (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
            (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
            ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
              (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
              (q : TimeDependentDensity d),
              (∀ t ∈ paperSolutionTimeInterval T,
                BolNormBounded beta (q t)
                  (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                    d).toReal) →
              ∀ (convention : InitialLinkBoundaryConvention)
                (ell : PositiveCumulantLayerIndex parameters.L),
                ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                RegularCandidateLeafSumDeficitNB hd two f0 finite ell convention C K Delta ∧
                  LaterErrorCandidateLeafSumDeficitOnNB hd two f0 finite ell convention
                    admissible C K Delta ∧
                  FirstErrorCandidateLeafSumDeficitOnNB hd two f0 finite ell admissible C K
                    Delta := by
  intro T beta A B0 _nonnegativeT betaPositive _nonnegativeA _nonnegativeB0
  set Bq := (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal
    with BqDef
  have BqNonnegative : 0 ≤ Bq := ENNReal.toReal_nonneg
  set reserve := min 1 (beta / 5) with reserveDef
  have reservePositive : 0 < reserve := lt_min one_pos (by positivity)
  have reserveUpper : reserve ≤ 1 := min_le_left _ _
  have reserveRoom : 5 * reserve ≤ beta := by
    have := min_le_right 1 (beta / 5)
    linarith
  obtain ⟨C₀, C₀Positive, perLayers⟩ := sector beta Bq betaPositive BqNonnegative
  refine ⟨C₀ * dyadicFactor d reserve,
    mul_pos C₀Positive (lt_of_lt_of_le one_pos (one_le_dyadicFactor d reserve)), ?_⟩
  intro L _positiveL C954 admissible regular954 error954
  set Cv := max 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2) with CvDef
  have CvOne : 1 ≤ Cv := le_max_left _ _
  have capRoom : ((velocityTailSizeExponent d L : ℕ) : ℝ) + 2 ≤ 2 * Cv := by
    have := le_max_right 1 ((((velocityTailSizeExponent d L : ℕ) : ℝ) + 2) / 2)
    linarith
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers L C954 Cv CvOne
  have C954Nonnegative : (0 : ℝ) ≤ C954 := Nat.cast_nonneg C954
  refine ⟨K₀ + 2 * (C954 : ℝ) + 1, by linarith, ?_⟩
  intro Delta DeltaPositive DeltaSmall
  let width : PositiveLayerWidth := ⟨⟨Delta, DeltaPositive.le⟩, NNReal.coe_pos.mp DeltaPositive⟩
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth width DeltaSmall
  refine ⟨min epsilonC (min (Real.exp (-max 1 (endDyadicConstant d reserve).toReal))
      (tailThreshold d reserve (max 1 (velocityTailLineConstant d beta Bq))
        (min 1 (C₀ * dyadicFactor d reserve * Delta)))),
    lt_min positiveC (lt_min (Real.exp_pos _) (tailThreshold_pos _ _ _ _)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    standing convention ell coveredBefore
  have widthLe : parameters.tau.1 ≤ width.1 := NNReal.coe_le_coe.mp widthBound
  have horizon : (parameters.L : ℝ) * (parameters.tau.1 : ℝ) ≤ T := by
    simpa only [BlueprintNativeLayerRecursion.nativeGridTime, NNReal.coe_mul,
      NNReal.coe_natCast] using gridBound
  have solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq := standing
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member outputConstants output exported traces
    have noTwo : (actualRegularImageCandidate cap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.2.noTwoOvSegments
    have rhoOne : 1 ≤ (actualRegularImageCandidate cap target candidate).definition71Rho := by
      apply Section92ActualLeafCountsB.one_le_definition71Rho_of_rootCard_pos
      rw [actualRegularImageCandidate_rootCard cap target candidate]
      exact nonempty.card_pos
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo (lowerNoWeakExport_core output exported)
    have noOBorn : NoOBornEmptyEndCore output.toPerLeafCore :=
      noOBornEmptyEndCore_of_traces output.toPerLeafCore traces
    have highest : (actualRegularImageCandidate cap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ :=
      normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (actualRegularImageCandidate cap target candidate) outputConstants
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) ell
      (Section92ActualLeafCountsB.member_of_regularQualifiedMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated noOBorn
      (regular954 parameters ell _ member _ outputConstants output exported) q ell.1
      coveredBefore highest T horizon solutionBound
      (originalSchedule (fullSourceImageRepresentative cap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound
  · intro later compatible' s positiveS rootCap target candidate member outputConstants
      admissibleConstants output exported traces
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have noOBorn : NoOBornEmptyEndCore output.toPerLeafCore :=
      noOBornEmptyEndCore_of_traces output.toPerLeafCore traces
    have highest : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ :=
      normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      outputConstants
      (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
        target candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated noOBorn
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (errorSourceImageRepresentative later hd compatible' rootCap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound
  · intro first s positiveS rootCap target candidate member outputConstants admissibleConstants
      output exported traces
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, _profileEq, _candidateAligned⟩ := perCandidate candidate
    have rhoOne : 1 ≤ (firstErrorImageCandidate first rootCap target candidate).definition71Rho :=
      Section92ActualLeafCountsB.one_le_definition71Rho_of_rootLabelSet _ (Finset.Icc 1 s)
        (Finset.nonempty_Icc.mpr positiveS) roots
    have noTwo : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.NoTwoOvSegments := member.1.2.noTwoOvSegments
    have separated := thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore output.toPerLeafCore
      noTwo exported
    have noOBorn : NoOBornEmptyEndCore output.toPerLeafCore :=
      noOBornEmptyEndCore_of_traces output.toPerLeafCore traces
    have highest : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.layers.bounds.ellHi ≤ ell.1 := member.1.1.1.2.1.le
    obtain ⟨unpaid, sides, bound⟩ :=
      normalized_originalPlus_le_leafScalarDeficit_sum_of_cappedAtNB
      hd cappedAt reserve betaPositive reservePositive reserveUpper reserveRoom capRoom
      BqNonnegative C₀Positive K₀Nonnegative parameters compatible sameL sameGamma small logSmall
      widthLe two f0 finite (firstErrorImageCandidate first rootCap target candidate)
      outputConstants
      (firstErrorImageCandidateInput hd two f0 finite first rootCap target
        candidate).toQualifiedSourceInput ell
      (Section92ActualLeafCountsB.member_of_normalizedErrorMember member) rfl rfl rhoOne
      output.toPerLeafCore noTwo separated noOBorn
      (error954 parameters ell _ member _ outputConstants admissibleConstants output exported)
      q ell.1 coveredBefore highest T horizon solutionBound
      (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
    refine ⟨unpaid, sides, ?_⟩
    rw [candidateOriginalPlusIntegral_eq_scheduled]
    exact bound

end Production

/-! ## The leaf-sum producer on the Outputs without O-born empty ends -/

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

/-- **The per-candidate leaf-sum producer with deficits on the Outputs without O-born empty
ends**: `UniformActualCandidateLeafSumProducerBoundedDeficit` (same quantifiers, same order) with
the three NB deficit heads. -/
def UniformActualCandidateLeafSumProducerBoundedDeficitNB (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ cStarBound : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ Delta : ℝ, 0 < Delta → Delta < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon ≤ epsilon0 →
          (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
          (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
            (q : TimeDependentDensity d),
            Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
            FiniteIntervalClassicalBoltzmannSolution T f0 q →
            Boltzmann.Main.maxwellianEssSupBound beta A q T →
            (∀ t ∈ paperSolutionTimeInterval T,
              BolNormBounded beta (q t)
                (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0
                  d).toReal) →
            ∀ (convention : InitialLinkBoundaryConvention)
              (ell : PositiveCumulantLayerIndex parameters.L),
              ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
              RegularCandidateLeafSumDeficitNB hd two f0 finite ell convention C K Delta ∧
                LaterErrorCandidateLeafSumDeficitOnNB hd two f0 finite ell convention
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta ∧
                FirstErrorCandidateLeafSumDeficitOnNB hd two f0 finite ell
                  (fun constants => constants.cStar ≤ cStarBound) C K Delta

/-- **The named inputs of the Section 9.2 per-leaf chain with deficits on the Outputs without
O-born empty ends**: the sector bound `CappedLeafSumDeficitInputNB` and the (9.54) counts of
`NinePointTwoPerLeafInputsBoundedDeficit` (the error-family constant depending on a bound of
`C*`). -/
structure NinePointTwoPerLeafInputsBoundedDeficitNB (d Gamma : ℕ) (hd : 2 ≤ d) : Prop where
  sector : CappedLeafSumDeficitInputNB d Gamma hd
  eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954
  eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
    Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954

/-- The unrestricted named inputs with deficits are NB inputs. -/
theorem ninePointTwoPerLeafInputsBoundedDeficitNB_of_deficit {d Gamma : ℕ} {hd : 2 ≤ d}
    (inputs : NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd) :
    NinePointTwoPerLeafInputsBoundedDeficitNB d Gamma hd :=
  ⟨cappedLeafSumDeficitInputNB_of_cappedLeafSumDeficitInput d Gamma hd inputs.sector,
    inputs.eq954Regular, inputs.eq954Error⟩

/-- **The bounded per-candidate leaf-sum producer with deficits on the Outputs without O-born
empty ends from the NB named inputs** (the proof of
`uniformActualCandidateLeafSumProducerBoundedDeficit_of_inputs`). -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_inputs (d Gamma : ℕ)
    (hd : 2 ≤ d) (inputs : NinePointTwoPerLeafInputsBoundedDeficitNB d Gamma hd) :
    UniformActualCandidateLeafSumProducerBoundedDeficitNB d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C954r, regular954⟩ := inputs.eq954Regular
  obtain ⟨C, positiveC, perL⟩ := candidateLeafSumsDeficitNB_of_capped d Gamma hd inputs.sector
    T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL cStarBound => ?_⟩
  obtain ⟨C954e, error954⟩ := inputs.eq954Error cStarBound
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL (max C954r C954e)
    (fun constants => constants.cStar ≤ cStarBound)
    (regular954.mono (le_max_left _ _)) (error954.mono (le_max_right _ _))
  refine ⟨K, nonnegativeK, fun Delta positiveDelta smallDelta => ?_⟩
  obtain ⟨epsilon0, positive0, sums⟩ := perWidth Delta positiveDelta smallDelta
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    _regularity _solution _maxwellian standing convention ell coveredBefore
  exact sums parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0
    finite q standing convention ell coveredBefore

end Producers

end

end Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly
