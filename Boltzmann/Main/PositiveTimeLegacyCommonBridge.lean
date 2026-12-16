module

public import Boltzmann.Estimates.PageSixtyTwoRemainderL1LegacyCommonBridge
public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Main.CommonPositiveTimeGlobalMaxwellianAnalyticReduction
public import Boltzmann.Main.PositiveTimeContextFamily

/-!
# Reduced legacy positive-time families through common consumers

This module forgets the dependent legacy enumeration payload of a supplied
`PositiveTimeContextFamily` at every positive time and retains all eleven
theorem-facing common-family fields.  It also packages exactly the seven
all-dimensional legacy analytic fields independent of the global Maxwellian
premise: `MainEstimates`, error-one and truncated-correlation AE
measurability, cumulant measurability, the legacy remainder boundary,
solution measurability, and exact unit mass.  The projection sends the main
estimates to their representation-neutral view and uses the displayed
legacy/common remainder iff only in its `.1`, legacy-to-common direction.
The seven-field package is a genuine reduced input.  No projection from the
stronger ten-field legacy package is added here.

In dimensions at most four, a second genuine legacy package omits the
remainder field as well.  Its forward common projection uses
`MainEstimates.toRepresentationNeutral` and transports the other five fields
definitionally; it does not use either direction of the legacy/common
remainder iff.  The common conditional consumer derives the omitted common
remainder from the projected Proposition-6.1 estimate and the supplied
`d <= 4` hypothesis.  This is a conditional side route, not a replacement for
the all-dimensional seven-field interface, and no adapter first requiring the
seven-field package is introduced.

The positive endpoints inherit equations (1.16) and (1.18), printed page 6;
Definition 1.6 and the supplied `tau = t / L` identity in equation (1.30),
printed page 13; equations (1.32) and (1.34), printed page 14; the positive
branch of Proposition 3.25 and equations (3.14)--(3.19), printed pages
33--34; Proposition 5.16, printed page 49; Propositions 6.1--6.3 and equations
(6.1)--(6.5), printed page 61; and Steps 1--5, printed page 62.  They do not
prove the interval subdivision also displayed in equation (1.30).  They use
the global equation-(1.16) bound only to restore the selected positive-time
Maxwellian field.  They require no `PaperBoltzmannSolution`, canonical
zero-time override, terminal truncation match, equation-(5.23) identity, or
page-54--56 raw-aggregate construction.

The conditional positive endpoint additionally uses the equation-(1.15)
Euclidean-unit-ball `Bol` norm, printed page 6, together with the exact cover
derived in Lean from `d <= 4` and only the second conjunct of Proposition
6.1/equation (6.2), printed page 61, to derive the omitted common remainder.
Equation (6.1) remains for the downstream Step-3 consumer.  The
all-dimensional positive endpoint instead keeps its supplied remainder and
uses neither equation (1.15) nor a `d <= 4` hypothesis.  Both positive
branches include equation (3.17).

The closed endpoints inherit the complete common map: Definition 1.3 and
equations (1.7)--(1.8), (1.11), printed page 5; Definition 1.4 and equations
(1.13), (1.16), (1.18), printed page 6; Definition 1.6 and equation (1.30),
printed page 13; equations (1.32), (1.34), printed page 14; Proposition 3.25
and equations (3.14)--(3.19), printed pages 33--34; equation (5.23), printed
page 43; Proposition 5.16, printed page 49; equation (5.70), printed page 54;
equations (5.74)--(5.80), printed page 55; the corrected route toward
equations (5.81)--(5.82), printed page 56; Propositions 6.1--6.3 and equations
(6.1)--(6.5), printed page 61; and Steps 1--5, printed page 62.  Their
canonical zero routes use equation (3.15), the initial-value clause of
equation (3.16), and the zero-layer clause of equation (3.18), never equation
(3.17).  Their positive branches still inherit the complete equations
(3.14)--(3.19).  In each closed endpoint, the same supplied global Maxwellian
bound restores the selected-time field and, together with
`PaperBoltzmannSolution.initial_eq` through the canonical auxiliary override,
supplies the zero-time initial spatial-density cap; neither use is reversed.
The canonical truncation match belongs only to auxiliary overridden data,
not to the caller's legacy data.

The conditional closed endpoint additionally inherits the same equation
(1.15)/equation (6.2) common-remainder conversion.  It is restricted
to `2 <= d <= 4`; it proves no cover in dimension five or above.  The
all-dimensional closed endpoint remains unchanged and continues to require
the explicit seventh remainder field.

The family, reduced packages, and endpoints are Lean-derived presentation
bridges, not verbatim paper statements.  Apart from the explicit forward
repackaging of supplied legacy data and the inherited conditional derivation
of the omitted common remainder, they construct no family, analytic-field
inhabitant, paper solution, global Maxwellian premise, enumeration payload,
or formula package.  The conditional route constructs no legacy remainder
and uses no legacy/common remainder iff.  They define no common-to-legacy
map, extend no fixed-root data to a global enumeration, infer no global bound
from selected contexts, strengthen no essential-supremum statement
pointwise, change no representative, and impose no sign on the Maxwellian
amplitude.  Downstream finiteness remains only almost everywhere.  They prove
no interval subdivision, all-dimensional six-field result, cover in
dimension five or above, or aggregate-to-termwise inference.  The endpoints
prove neither printed equation (5.81), complete equation (5.82), Proposition
5.18 in full, the missing `B0` estimate, the allowed dependencies of `L` and
`Cstar14`, nor Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set MeasureTheory Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- Forget the legacy enumeration payload pointwise while retaining every
common positive-time family field definitionally. -/
noncomputable def PositiveTimeContextFamily.toCommon
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) :
    CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow where
  context t := (mainEstimateContextEquivCommonLegacy d (family.context t)).1
  layerCount_eq t := family.layerCount_eq t
  tau_eq_div t := family.tau_eq_div t
  epsilon_eq t := family.epsilon_eq t
  beta_eq t := family.beta_eq t
  Cstar14_eq t := family.Cstar14_eq t
  solution_eq t := family.solution_eq t
  initial t := family.initial t
  initialDensity_eq t := family.initialDensity_eq t
  matchesInitialLaw t := family.matchesInitialLaw t
  matchesOriginalFlow t := family.matchesOriginalFlow t

/-- The genuine seven legacy analytic fields independent of the supplied
global Maxwellian bound.  This does not require the three deleted full-input
fields. -/
structure PositiveTimeCoreAnalyticInputsWithoutMaxwellian
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) : Prop where
  mainEstimates : ∀ t, MainEstimates (family.context t)
  errorOne_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| → ∀ ell,
      AEMeasurable
        (fun z : PaperConfiguration d s ↦
          ENNReal.ofReal
            |(family.context t).data.errorOne s
              ((family.context t).parameters.layerTime ell) z|) volume
  truncatedCorrelation_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      AEMeasurable
        ((family.context t).data.truncatedCorrelation s
          (family.context t).parameters.finalTime) volume
  cumulant_measurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      ∀ H : PaperLabelSubset s, H.1.Nonempty →
        Measurable
          ((family.context t).data.cumulant H.1
            ((family.context t).parameters.layerTime
              (family.context t).layerCount))
  remainderL1 : ∀ t,
    Proposition61L1RemainderBoundAt
      (family.context t) (family.context t).layerCount
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
  solution_mass : ∀ t,
    (∫⁻ z : Boltzmann.PhasePoint d,
      (family.context t).solution
        ((family.context t).time (family.context t).layerCount) z ∂volume) = 1

/-- Project a supplied reduced legacy package to the exact common seven-field
package.  The remainder bridge is used only in the legacy-to-common direction. -/
theorem PositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommon
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs : PositiveTimeCoreAnalyticInputsWithoutMaxwellian family) :
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family.toCommon where
  mainEstimates t := (inputs.mainEstimates t).toRepresentationNeutral
  errorOne_aemeasurable t s hs1 hslog ell := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy] using
      inputs.errorOne_aemeasurable t s hs1 hslog ell
  truncatedCorrelation_aemeasurable t s hs1 hslog := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy] using
      inputs.truncatedCorrelation_aemeasurable t s hs1 hslog
  cumulant_measurable t s hs1 hslog H hH := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount] using
      inputs.cumulant_measurable t s hs1 hslog H hH
  remainderL1 t := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount] using
      (proposition61L1RemainderBoundAt_legacy_iff_common
        (family.context t) (family.context t).layerCount).1
        (inputs.remainderL1 t)
  solution_measurable t := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount,
      MainEstimateCommonContext.time,
      MainEstimateContext.time] using
      inputs.solution_measurable t
  solution_mass t := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount,
      MainEstimateCommonContext.time,
      MainEstimateContext.time] using
      inputs.solution_mass t

/-- The reduced legacy package feeds the all-dimensional positive common
endpoint without requiring a paper-solution premise. -/
theorem
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          PositiveTimeCoreAnalyticInputsWithoutMaxwellian family →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : Ioc (0 : ℝ≥0) T,
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.1 (f (t.1 : ℝ)) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow hmax epsilon hepsilon hepsilon_le family inputs
  exact hpositive f0 f originalFlow hmax epsilon hepsilon hepsilon_le
    family.toCommon inputs.toCommon

/-- The same reduced legacy package feeds the all-dimensional closed common
endpoint when the independent paper-solution premise is supplied. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          PositiveTimeCoreAnalyticInputsWithoutMaxwellian family →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    family.toCommon inputs.toCommon

/-- The six legacy analytic fields independent of both the global Maxwellian
bound and the supplied all-dimensional remainder. -/
structure PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) : Prop where
  mainEstimates : ∀ t, MainEstimates (family.context t)
  errorOne_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| → ∀ ell,
      AEMeasurable
        (fun z : PaperConfiguration d s ↦
          ENNReal.ofReal
            |(family.context t).data.errorOne s
              ((family.context t).parameters.layerTime ell) z|) volume
  truncatedCorrelation_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      AEMeasurable
        ((family.context t).data.truncatedCorrelation s
          (family.context t).parameters.finalTime) volume
  cumulant_measurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      ∀ H : PaperLabelSubset s, H.1.Nonempty →
        Measurable
          ((family.context t).data.cumulant H.1
            ((family.context t).parameters.layerTime
              (family.context t).layerCount))
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
  solution_mass : ∀ t,
    (∫⁻ z : Boltzmann.PhasePoint d,
      (family.context t).solution
        ((family.context t).time (family.context t).layerCount) z ∂volume) = 1

/-- Project the six supplied legacy fields forward to the common six-field
package. -/
theorem PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder.toCommon
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs :
      PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder family) :
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
      family.toCommon where
  mainEstimates t := (inputs.mainEstimates t).toRepresentationNeutral
  errorOne_aemeasurable t s hs1 hslog ell := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy] using
      inputs.errorOne_aemeasurable t s hs1 hslog ell
  truncatedCorrelation_aemeasurable t s hs1 hslog := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy] using
      inputs.truncatedCorrelation_aemeasurable t s hs1 hslog
  cumulant_measurable t s hs1 hslog H hH := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount] using
      inputs.cumulant_measurable t s hs1 hslog H hH
  solution_measurable t := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount,
      MainEstimateCommonContext.time,
      MainEstimateContext.time] using
      inputs.solution_measurable t
  solution_mass t := by
    simpa [PositiveTimeContextFamily.toCommon,
      mainEstimateContextEquivCommonLegacy,
      MainEstimateCommonContext.layerCount,
      MainEstimateCommonContext.time,
      MainEstimateContext.time] using
      inputs.solution_mass t

/-- The conditional positive legacy endpoint in dimensions two through four. -/
theorem
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hd4 : d ≤ 4) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder family →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : Ioc (0 : ℝ≥0) T,
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.1 (f (t.1 : ℝ)) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
      d L T beta maxwellianA Cstar14 hd hd4 hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow hmax epsilon hepsilon hepsilon_le family inputs
  exact hpositive f0 f originalFlow hmax epsilon hepsilon hepsilon_le
    family.toCommon inputs.toCommon

/-- The conditional closed legacy endpoint in dimensions two through four. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hd4 : d ≤ 4) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder family →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
      d L T beta maxwellianA Cstar14 hd hd4 hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    family.toCommon inputs.toCommon

end

end Boltzmann.Main

#print axioms Boltzmann.Main.PositiveTimeContextFamily.toCommon
#print axioms Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommon
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
#print axioms Boltzmann.Main.PositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder.toCommon
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_legacyContextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_legacyContextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
