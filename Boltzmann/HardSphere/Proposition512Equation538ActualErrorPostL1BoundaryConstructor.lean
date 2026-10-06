module

public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPostL1Series
public import Boltzmann.HardSphere.Proposition512Equation538UnsignedOperatorHasSum

/-!
# Constructing the actual-error post-L1 boundary

The coarse actual-error boundary after equation (5.38) asks for a `HasSum`
identifying the complete factorial series of equation-(5.17) physical
majorants with an inverse-rescaled equation-(5.32) unsigned output.  That
series identity should not be independent physical data.

This file derives it from equation (5.35).  The only new cross-carrier input
is a fixed-tail equality: the `1 / k!`-weighted full-carrier equation-(5.17)
majorant marginal equals the concrete equation-(5.32) unsigned operator
applied to the corresponding preceding-layer signed factorial tail term.
Both sides already contain exactly one factor `1 / k!`.

The preceding signed terms are nonnegative and have their genuine equation-
(5.35) sum.  The explicit associated-transport realization therefore sends
this `HasSum` through its unsigned operator.  Linearity is used only for the
single finite scalar multiplying the resulting sum; no continuity of an
arbitrary algebraic operator is asserted.

The tail-integrability and non-root integral--series fields below are the
analytic inputs already required by the target post-`L1` boundary.  They are
unrelated to the new cross-carrier identification and cannot be derived from
the equation-(5.35) pointwise series alone.  Every field is indexed by the
normalized no-link physical support predicate; a linked normalized exact
error representative creates no sector, chart, or analytic obligation.  The
local sector's Definition-1.6(7) estimate remains an explicit conditional
boundary here; the next strict source-coherence module must derive it from the
physical complement-collapse boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## The preceding equation-(5.35) factorial terms -/

/-- The preceding-layer signed tail term corresponding to one complementary
particle count `k`.  This is the named equation-(5.35) summand, so it already
contains exactly one reciprocal factorial `1 / k!`. -/
def definition538Equation535PreviousFactorialTailTerm
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (m k : ℕ) :
    Definition57Function (Boltzmann.Configuration d m) :=
  fun configuration ↦
    definition48TruncatedSignedCorrelationSummand data
      (definition48PreviousLayerOfFin i) m configuration k

/-- The genuine preceding-layer factorial tail series, pointwise on the
retained `m`-particle carrier. -/
def definition538Equation535PreviousFactorialTailSeries
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ) :
    Definition57Function (Boltzmann.Configuration d m) :=
  fun configuration ↦
    definition538PostL1SignedTailSeries data realBoundary
      (definition48PreviousLayerOfFin i) m configuration

/-- Compatibility makes every preceding factorial tail term nonnegative. -/
theorem definition538Equation535PreviousFactorialTailTerm_nonnegative
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (i : Fin parameters.L) (m k : ℕ)
    (configuration : Boltzmann.Configuration d m) :
    0 ≤ definition538Equation535PreviousFactorialTailTerm
      data i m k configuration := by
  exact definition48TruncatedSignedCorrelationSummand_nonnegative
    data compatibility (definition48PreviousLayerOfFin i) m configuration k

/-- The preceding factorial terms have the named pointwise series as their
genuine sum. -/
theorem definition538Equation535PreviousFactorialTailTerm_hasSum
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (m : ℕ)
    (configuration : Boltzmann.Configuration d m) :
    HasSum
      (fun k : ℕ ↦
        definition538Equation535PreviousFactorialTailTerm
          data i m k configuration)
      (definition538Equation535PreviousFactorialTailSeries
        data realBoundary i m configuration) := by
  exact definition538PostL1SignedTailSeries_hasSum data realBoundary
    (definition48PreviousLayerOfFin i) m configuration

/-! ## The exact equation-(5.35) target function -/

/-- On an exact error carrier, the preceding factorial tail series is the
inverse grand-canonical rescaling times the absolute preceding correlation.
This is the function used as the equation-(5.32) input.  The absolute value
changes nothing because the truncated correlation is nonnegative. -/
theorem
    definition538Equation535PreviousFactorialTailSeries_eq_inverseRescaledCorrelation
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    definition538Equation535PreviousFactorialTailSeries data realBoundary i
        M.1.data.incidence.lineCount =
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) •
        (fun configuration : Boltzmann.Configuration d
            M.1.data.incidence.lineCount ↦
          |definition48TruncatedCorrelation data decomposition analytic
            (definition48PreviousLayerOfFin i)
            M.1.data.incidence.lineCount configuration|) := by
  funext configuration
  unfold definition538Equation535PreviousFactorialTailSeries
  rw [definition538_postL1SignedTailSeries_eq_previousTruncatedCorrelation
    data decomposition analytic compatibility realBoundary i
      M.1.data.incidence.lineCount configuration]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [abs_of_nonneg
    (definition48TruncatedCorrelation_nonnegative data decomposition analytic
      (definition48PreviousLayerOfFin i)
      M.1.data.incidence.lineCount configuration)]
  rw [M.1.data.incidence.particleLineNumber_eq_lineCount]

/-! ## Passing equation (5.35) through the concrete unsigned operator -/

/-- The concrete equation-(5.32) unsigned realization maps the genuine
preceding factorial `HasSum` to the inverse-rescaled upper output.

This theorem uses the preimage-series implementation of the unsigned
operator.  It is not an infinite-series continuity theorem for an arbitrary
`Module.End`. -/
theorem
    definition538Equation535UnsignedPreviousFactorialTailTerm_hasSum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    HasSum
      (fun k : ℕ ↦
        (realizations M).unsignedOperator
          (definition538Equation535PreviousFactorialTailTerm data i
            M.1.data.incidence.lineCount k)
          configuration)
      (parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
        definition538Equation532PreviousUpperOutput data decomposition
          analytic i realizations M configuration) := by
  have mappedHasSum :=
    (realizations M).unsignedOperator_hasSum_of_nonnegative
      (fun k : ℕ ↦
        definition538Equation535PreviousFactorialTailTerm data i
          M.1.data.incidence.lineCount k)
      (definition538Equation535PreviousFactorialTailSeries
        data realBoundary i M.1.data.incidence.lineCount)
      (fun k retainedConfiguration ↦
        definition538Equation535PreviousFactorialTailTerm_nonnegative
          data compatibility i M.1.data.incidence.lineCount k
            retainedConfiguration)
      (fun retainedConfiguration ↦
        definition538Equation535PreviousFactorialTailTerm_hasSum
          data realBoundary i M.1.data.incidence.lineCount
            retainedConfiguration)
      configuration
  have seriesFunction :=
    definition538Equation535PreviousFactorialTailSeries_eq_inverseRescaledCorrelation
      data decomposition analytic compatibility realBoundary i M
  have seriesFunctionOnRealizationCarrier :
      definition538Equation535PreviousFactorialTailSeries data realBoundary i
          M.1.data.incidence.lineCount =
        parameters.epsilon ^
            (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) •
          (fun configuration : Boltzmann.Configuration d
              (definition57ExactFErrorToOneLayerMolecule
                (parameters.definition57ParametersAt i) (i.1 + 1) s M).molecule.data.incidence.lineCount ↦
            |definition48TruncatedCorrelation data decomposition analytic
              (definition48PreviousLayerOfFin i)
              (definition57ExactFErrorToOneLayerMolecule
                (parameters.definition57ParametersAt i) (i.1 + 1) s M).molecule.data.incidence.lineCount
              configuration|) := by
    change definition538Equation535PreviousFactorialTailSeries data
        realBoundary i M.1.data.incidence.lineCount =
      parameters.epsilon ^
          (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) •
        (fun configuration : Boltzmann.Configuration d
            M.1.data.incidence.lineCount ↦
          |definition48TruncatedCorrelation data decomposition analytic
            (definition48PreviousLayerOfFin i)
            M.1.data.incidence.lineCount configuration|)
    exact seriesFunction
  have mappedTarget :
      (realizations M).unsignedOperator
          (definition538Equation535PreviousFactorialTailSeries
            data realBoundary i M.1.data.incidence.lineCount)
          configuration =
        parameters.epsilon ^
            (-(((d - 1) * M.1.data.incidence.particleLineNumber : ℕ) : ℤ)) *
          definition538Equation532PreviousUpperOutput data decomposition
            analytic i realizations M configuration := by
    rw [seriesFunctionOnRealizationCarrier,
      (realizations M).unsignedOperator.map_smul]
    unfold definition538Equation532PreviousUpperOutput
    rw [definition57Equation532Input_previousTruncatedDensity
      data decomposition analytic i
        (definition57ExactFErrorToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s M)]
    rfl
  rw [mappedTarget] at mappedHasSum
  exact mappedHasSum

/-! ## Fine-grained constructor boundary -/

/-- The fine-grained data sufficient to construct the coarse actual-error
post-`L1` boundary.

The sole new physical cross-carrier field is
`fixedTailMajorant_eq_unsignedPreviousFactorialTail`.  Its left side is the
full-carrier equation-(5.17) physical-majorant marginal with one explicit
`1 / k!`; its right side applies the distinct equation-(5.32) unsigned
operator to the equation-(5.35) summand, which already has the same single
`1 / k!`.  No factorial is inserted by this structure.

The remaining fields are exactly the chart and analytic certificates already
required by `Definition538Equation517ActualErrorPostL1Boundary`. -/
structure Definition538Equation517ActualErrorPostL1ConstructorBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Prop where
  realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
    (realizations M).flow.dynamics.labels =
      remark513PhysicalNormalizedLineLabeling M.1 support.1
  tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M) k,
    Definition538Equation517ActualErrorTailIntegralBoundary
      (sectors M support k)
  fixedTailMajorant_eq_unsignedPreviousFactorialTail :
    ∀ (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      k configuration,
      definition538Equation517PhysicalMajorantFactorialTailTerm
          sectors M support k configuration =
        (realizations M).unsignedOperator
          (definition538Equation535PreviousFactorialTailTerm data i
            M.1.data.incidence.lineCount k)
          configuration
  nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        sectors M support root)

namespace Definition538Equation517ActualErrorPostL1ConstructorBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-- Construct the coarse actual-error post-`L1` boundary.  Its physical-
majorant `HasSum` is a theorem from the fixed-tail identification and the
preceding equation-(5.35) series; it is not stored in the fine boundary. -/
theorem toActualErrorPostL1Boundary
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary : Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family sectors realizations) :
    Definition538Equation517ActualErrorPostL1Boundary data decomposition
      analytic i family sectors realizations where
  realization_chart := boundary.realization_chart
  tail_integrable := boundary.tail_integrable
  physicalMajorant_hasSum := by
    intro M support configuration
    simpa only [boundary.fixedTailMajorant_eq_unsignedPreviousFactorialTail
      M support] using
        definition538Equation535UnsignedPreviousFactorialTailTerm_hasSum
          data decomposition analytic compatibility realBoundary i
            realizations M configuration
  nonroot_integral_tsum := boundary.nonroot_integral_tsum

end Definition538Equation517ActualErrorPostL1ConstructorBoundary

end

end Boltzmann.HardSphere
