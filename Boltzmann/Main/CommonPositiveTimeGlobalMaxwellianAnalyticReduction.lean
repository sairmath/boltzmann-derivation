module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.FinalTimeCommonContextBridge
public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Main.Proposition518Equation570CanonicalLayerZeroClosedTimeContextFamily
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Global Maxwellian reduction for common analytic inputs

The global equation-(1.16) essential-supremum premise on the real interval
`[0, T]` already implies the selected positive-time Maxwellian field once a
common family supplies its beta, solution, layer-count, and width equalities.
This module removes exactly that redundant field from the original analytic
input bundle and applies the resulting nine-field bundle to the common
canonical layer-zero closed-time theorem.  It also packages the AE-minimal
seven fields, restores only the selected-time Maxwellian field to obtain the
eight-field core, and feeds both the positive-time core theorem and the final
canonical auxiliary-override closed-time core theorem.  In dimensions at most
four, the six-field package now also feeds the positive-time theorem directly,
without the paper-solution or canonical zero-time premises of the closed route.

The direct new source map is equation (1.16), printed page 6, specialized at
each selected real time, together with Definition 1.6 and equation (1.30),
printed page 13, which identify that time from `tau = t / L`.  This module
transports the supplied width identity and does not prove the interval
subdivision also displayed in equation (1.30).  The former closed-time
wrappers inherit
Definition 1.3 and equations (1.7)--(1.8), (1.11), page 5; Definition 1.4 and
equations (1.13), (1.16), (1.18), page 6; Definition 1.6 and equation (1.30),
page 13; equations (1.32), (1.34), page 14;
the positive branch of Proposition 3.25 and equations (3.14)--(3.19), pages
33--34; equation (5.23), page 43; Proposition 5.16, page 49; equation (5.70),
page 54; equations (5.74)--(5.80), page 55; the corrected route toward
equations (5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations
(6.1)--(6.5), page 61; and Steps 1--5, page 62.  The inherited canonical zero
route uses equation (3.15), the initial-value clause of equation (3.16), and
the zero-layer clause of equation (3.18); it does not use equation (3.17).
The positive-time endpoints instead inherit equations (1.16), (1.18), page 6;
Definition 1.6 and equation (1.30), page 13; equations (1.32),
(1.34), page 14; the positive branch of Proposition 3.25 and equations
(3.14)--(3.19), pages 33--34; Proposition 5.16, page 49; Propositions
6.1--6.3 and equations (6.1)--(6.5), page 61; and Steps 1--5, page 62.  They
do not use the canonical zero route or the page-54--56 raw-aggregate
construction.  The closed endpoints instead retain the complete closed map.
They use the same global bound both to restore the selected-time
field and, through the canonical auxiliary override, to derive the zero-time
initial spatial-density cap; neither use is reversed.  The reduced bundles
and specializations are Lean-derived, not verbatim paper statements.

Apart from the forward nine-to-seven projection, this reduction constructs
no common family and none of the seven core analytic fields: neutral main
estimates, error-one and truncated-correlation AE measurability, cumulant
measurability, the common remainder, solution measurability, and unit mass
all remain explicit.  The old nine-field and full ten-field compatibility
interfaces remain unchanged.  The seven-to-eight upgrader supplies only the
selected-time Maxwellian field from the independent global bound; intrinsic
`fA` measurability and solution finiteness only almost everywhere are still
discharged downstream by the committed final assembly.  It does not infer
the global bound from selected-time data, strengthen an essential-supremum
bound to a pointwise bound, change a representative, impose a sign on the
Maxwellian amplitude, reconstruct Formulae or an enumeration payload,
reverse a representation, or infer termwise information from an aggregate
statement.  The positive endpoints still cover no zero or closed time.  The
appended closed endpoint keeps the `PaperBoltzmannSolution`, global
Maxwellian bound, common family, and all seven core fields explicit.  It
constructs none of them; it only upgrades the supplied seven-field package
to the eight-field core and calls the canonical theorem.  The canonical
truncation match belongs only to auxiliary overridden data, never to the
caller's original package.

No current all-dimensional argument removes the seven-field common remainder
premise: the existing `Bol`-to-`L1` route needs `LatticeBallsCover d`,
available exactly for `d <= 4`.  The appended six-field package therefore
removes that premise only on the conditional side branch `d <= 4`.  It uses
equation (6.2) from the supplied neutral Proposition-6.1 estimate at each
selected context and equation (1.15), printed page 6, to construct the exact
common remainder.  Equation (6.1), printed page 61, is consumed only later by
Step 3, printed page 62.
The resulting positive and closed endpoints are restricted by both `2 <= d`
and `d <= 4`; neither replaces nor weakens the preceding all-dimensional
seven-field endpoints.  The positive endpoint keeps the global Maxwellian
bound, common family, and all six fields explicit, but needs no
`PaperBoltzmannSolution`, canonical auxiliary override, or zero-time seam.

The dimension-four upgrader constructs only the omitted remainder field.  It
does not construct the common family, any of the six supplied fields, the
paper solution, or the global Maxwellian premise.  It does not infer a
lattice cover in dimension five or above, change the Euclidean unit balls,
use a legacy payload, reverse a representation, or infer termwise data from
an aggregate statement.  The conditional positive endpoint uses the global
Maxwellian bound only at selected positive times.  The closed endpoint retains
both its selected-time and zero-time uses of that bound, the auxiliary-only
canonical truncation match, and the complete inherited closed-time source map.
A legacy-to-common projection is lower-priority compatibility work.  This
module proves neither printed equation (5.81), complete equation (5.82),
Proposition 5.18, `B0`, nor Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set MeasureTheory Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- All fields of `CommonPositiveTimeAnalyticInputs` except the selected-time
Maxwellian bound, which follows from the independent global paper bound. -/
structure CommonPositiveTimeAnalyticInputsWithoutMaxwellian
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow) : Prop where
  mainEstimates : ∀ t,
    RepresentationNeutralMainEstimates (family.context t)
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
  fA_measurable : ∀ t,
    Measurable
      ((family.context t).data.fA
        ((family.context t).parameters.layerTime
          (family.context t).layerCount))
  cumulant_measurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      ∀ H : PaperLabelSubset s, H.1.Nonempty →
        Measurable
          ((family.context t).data.cumulant H.1
            ((family.context t).parameters.layerTime
              (family.context t).layerCount))
  remainderL1 : ∀ t,
    CommonProposition61L1RemainderBoundAt
      (family.context t) (family.context t).layerCount
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
  solution_ne_top : ∀ t z,
    (family.context t).solution
      ((family.context t).time (family.context t).layerCount) z ≠ ⊤
  solution_mass : ∀ t,
    (∫⁻ z : Boltzmann.PhasePoint d,
      (family.context t).solution
        ((family.context t).time (family.context t).layerCount) z ∂volume) = 1

/-- Specialize the global equation-(1.16) bound to each selected family time
and restore the full analytic-input record. -/
theorem
    CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow}
    (inputs : CommonPositiveTimeAnalyticInputsWithoutMaxwellian family)
    (hmax : maxwellianEssSupBound beta maxwellianA f (T : ℝ)) :
    CommonPositiveTimeAnalyticInputs family maxwellianA where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  fA_measurable := inputs.fA_measurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 := inputs.remainderL1
  solution_measurable := inputs.solution_measurable
  solution_ne_top := inputs.solution_ne_top
  solution_mass := inputs.solution_mass
  maxwellian_bound t := by
    have htau_ctx :
        (family.context t).parameters.tau.1 =
          t.1 / ((family.context t).layerCount : ℝ≥0) := by
      rw [family.tau_eq_div t, family.layerCount_eq t]
    have hselected :
        (family.context t).time (family.context t).layerCount =
          (t.1 : ℝ) :=
      (family.context t).selectedTime_eq_of_tau_eq_div t.1 htau_ctx
    rw [family.beta_eq t, family.solution_eq t, hselected]
    exact hmax (t.1 : ℝ)
      ⟨by exact_mod_cast t.2.1.le, by exact_mod_cast t.2.2⟩

/-- The common canonical override needs no separately supplied selected-time
Maxwellian field when the global paper bound is already present. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_analyticInputsWithoutMaxwellian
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
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputsWithoutMaxwellian family →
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
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs s hs1 hslog t ht
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    family (inputs.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
      hmax)
    s hs1 hslog t ht

/-- The seven AE-minimal fields not supplied by the global equation-(1.16)
Maxwellian bound. -/
structure CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow) : Prop where
  mainEstimates : ∀ t,
    RepresentationNeutralMainEstimates (family.context t)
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
    CommonProposition61L1RemainderBoundAt
      (family.context t) (family.context t).layerCount
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
  solution_mass : ∀ t,
    (∫⁻ z : Boltzmann.PhasePoint d,
      (family.context t).solution
        ((family.context t).time (family.context t).layerCount) z ∂volume) = 1

/-- Forget the two stronger fields already discharged by the AE-minimal
consumer.  This is a forward projection from the existing nine-field bundle. -/
theorem CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCore
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow}
    (inputs : CommonPositiveTimeAnalyticInputsWithoutMaxwellian family) :
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 := inputs.remainderL1
  solution_measurable := inputs.solution_measurable
  solution_mass := inputs.solution_mass

/-- The global equation-(1.16) bound supplies the selected-time Maxwellian
field of the eight-field core.  No converse is asserted. -/
theorem
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeCoreAnalyticInputs_of_maxwellianEssSupBound
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow}
    (inputs : CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family)
    (hmax : maxwellianEssSupBound beta maxwellianA f (T : ℝ)) :
    CommonPositiveTimeCoreAnalyticInputs family maxwellianA where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 := inputs.remainderL1
  solution_measurable := inputs.solution_measurable
  solution_mass := inputs.solution_mass
  maxwellian_bound t := by
    have htau_ctx :
        (family.context t).parameters.tau.1 =
          t.1 / ((family.context t).layerCount : ℝ≥0) := by
      rw [family.tau_eq_div t, family.layerCount_eq t]
    have hselected :
        (family.context t).time (family.context t).layerCount =
          (t.1 : ℝ) :=
      (family.context t).selectedTime_eq_of_tau_eq_div t.1 htau_ctx
    rw [family.beta_eq t, family.solution_eq t, hselected]
    exact hmax (t.1 : ℝ)
      ⟨by exact_mod_cast t.2.1.le, by exact_mod_cast t.2.2⟩

/-- The positive-time theorem needs only the seven fields independent of the
global equation-(1.16) Maxwellian premise. -/
theorem
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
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
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family →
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
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow hmax epsilon hepsilon hepsilon_le family inputs
  exact hpositive f0 f originalFlow epsilon hepsilon hepsilon_le family
    (inputs.toCommonPositiveTimeCoreAnalyticInputs_of_maxwellianEssSupBound
      hmax)

/-- The final closed-time canonical endpoint needs only the seven analytic
fields independent of the supplied global equation-(1.16) Maxwellian bound.
The canonical truncation match is constructed only for auxiliary overridden
data, not for the caller's original dependency package. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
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
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family →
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
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs s hs1 hslog t ht
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    family
    (inputs.toCommonPositiveTimeCoreAnalyticInputs_of_maxwellianEssSupBound
      hmax)
    s hs1 hslog t ht

/-- The six AE-minimal fields independent of the global Maxwellian bound and
the dimension-at-most-four common remainder conversion. -/
structure CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow) : Prop where
  mainEstimates : ∀ t,
    RepresentationNeutralMainEstimates (family.context t)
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

/-- In dimensions at most four, Proposition 6.1 supplies the sole omitted
common remainder field. -/
theorem
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder.toCommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian_of_dimension_le_four
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow}
    (inputs :
      CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder family)
    (hd4 : d ≤ 4) :
    CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian family where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 t :=
    commonProposition61L1RemainderBoundAt_of_dimension_le_four hd4
      ((inputs.mainEstimates t).proposition61
        (family.context t).layerCount le_rfl)
  solution_measurable := inputs.solution_measurable
  solution_mass := inputs.solution_mass

/-- The final canonical endpoint in dimensions two through four, with only
the six genuinely independent common analytic fields. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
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
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
            family →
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
    family
    (inputs.toCommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian_of_dimension_le_four
      hd4)

/-- The positive-time endpoint in dimensions two through four uses the same
six-field package but requires no paper solution or canonical zero-time
construction. -/
theorem
    exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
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
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
            family →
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
  exact hpositive f0 f originalFlow hmax epsilon hepsilon hepsilon_le family
    (inputs.toCommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian_of_dimension_le_four
      hd4)

end

end Boltzmann.Main

#print axioms Boltzmann.Main.CommonPositiveTimeAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_analyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCore
#print axioms Boltzmann.Main.CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeCoreAnalyticInputs_of_maxwellianEssSupBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder
#print axioms Boltzmann.Main.CommonPositiveTimeCoreAnalyticInputsWithoutMaxwellianAndRemainder.toCommonPositiveTimeCoreAnalyticInputsWithoutMaxwellian_of_dimension_le_four
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_maxwellianEssSupBound_of_coreAnalyticInputsWithoutMaxwellianAndRemainder_of_dimension_le_four
