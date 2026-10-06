module

public import Boltzmann.HardSphere.Proposition512Equation533PhysicalConcreteSource
public import Boltzmann.HardSphere.Remark513Equation534UpperSummability

/-!
# Proposition 5.12 from the concrete physical source

This file gives the source-facing recurrence endpoint of Proposition 5.12.
The error `Err` is defined to be the complete integrated orbit of the genuine
equation-(5.17) `O1` source.  It is the same real number in the recurrence and
in the absolute upper estimate.  In particular, it is neither the signed
Penrose exact-error auxiliary nor the unsigned equation-(5.32) majorant.

The pointwise core is followed by a uniform boundary over every paper root
configuration.  The final theorem fixes a positive paper layer `i + 1` and a
positive root number `s`, works in the paper's ambient range `d >= 2`, and
quantifies the two displayed conclusions of equation (5.33) over every root
configuration `z`.  The explicit source-assembly and
equation-(5.32)--(5.34) boundary arguments keep the still-required geometric
and analytic inputs visible; this file does not assert inhabitants of those
boundaries.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## The actual recurrence error -/

/-- The source-derived candidate for `Err` in Proposition 5.12: the complete
Remark-5.13 orbit sum of the genuine retained `O1` branch of equation (5.17).
The recurrence theorem below uses the concrete source assembly to identify
this candidate with the residual left after equations (5.35)--(5.39).

The sum contains exactly one factor `1 / (|M|_p - s)!` in every orbit term.
Its summability and its domination by the unsigned equation-(5.32) orbit are
proved when the recurrence theorem below is assembled. -/
def definition512PhysicalActualError
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s) : ℝ :=
  ∑' index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    definition512Equation533PhysicalActualErrorOrbit decomposition analytic
      compatibility realBoundary i family sources unsignedBlocks realizations
        actualAssembly z index

/-- The concrete source assembly proves genuine summability of every term in
`definition512PhysicalActualError`; the named error never relies on the
fallback value of `tsum` for a nonsummable family. -/
theorem definition512PhysicalActualError_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (sourceAssembly :
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z) :
    Summable
      (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations actualAssembly z) := by
  exact sourceAssembly.actual.orbit_summable

/-- The genuine actual-error orbit has the named Proposition-5.12 error as
its sum. -/
theorem definition512PhysicalActualError_hasSum
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (sourceAssembly :
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z) :
    HasSum
      (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations actualAssembly z)
      (definition512PhysicalActualError decomposition analytic compatibility
        realBoundary i family sources unsignedBlocks realizations
          actualAssembly z) :=
  (definition512PhysicalActualError_summable sourceAssembly).hasSum

/-! ## The pointwise recurrence -/

/-- Pointwise core of **Proposition 5.12 (recurrence formula).**  The current
correlation is the Definition-5.11 regular class sum plus the actual
equation-(5.17) error, and the absolute value of that same error is bounded by
the Definition-5.11 unsigned error-class sum.

The zero-based index `i : Fin L` represents the paper layer `ell = i + 1`;
the preceding density is therefore evaluated at layer `i`. -/
theorem proposition512_physicalRecurrence_pointwise
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (_dimensionAtLeastTwo : 2 ≤ d)
    (_rootNumberPositive : 1 ≤ s)
    (sourceAssembly :
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z)
    (boundary : Definition512Equation533PhysicalConcreteSourceBoundary data
      decomposition analytic i penrose realizations z) :
    (definition533TargetTruncatedCorrelation
        data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s boundary.equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity
            data decomposition analytic i)
          boundary.densityInvariant boundary.regularIntegrableFamily
          moleculeClass z) +
        definition512PhysicalActualError decomposition analytic compatibility
          realBoundary i family sources unsignedBlocks realizations
            actualAssembly z) ∧
      |definition512PhysicalActualError decomposition analytic compatibility
          realBoundary i family sources unsignedBlocks realizations
            actualAssembly z| ≤
        ∑' moleculeClass : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FErrorEquation532UpperTerm
            (parameters.definition57ParametersAt i) s realizations
            boundary.upperNaturality
            (definition533PreviousTruncatedDensity
              data decomposition analytic i)
            (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              boundary.densityInvariant)
            boundary.upperIntegrableFamily
            moleculeClass z := by
  simpa only [definition512PhysicalActualError] using
    Definition512Equation533PhysicalConcreteSourceBoundary.equation533
      sourceAssembly boundary

/-! ## Uniform paper boundary -/

/-- The complete explicit input boundary for Proposition 5.12 at one positive
layer and one positive root number, uniformly over every paper root
configuration.

Only the concrete source assembly and upper-orbit summability vary with the
root configuration.  Normalized physical equation-(5.15) covariance on
exact regular representatives, finite-coordinate density covariance,
charted integrability, and upper naturality are common family-level inputs.
This is `Type`-valued because each source assembly contains concrete
normalizations and transport data.  No inhabitant is asserted here. -/
structure Definition512PhysicalConcreteRecurrenceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) : Type where
  /-- Concrete equations-(5.35)--(5.39) source assembly at every root
  configuration. -/
  sourceAssembly : ∀ z : PaperConfiguration d s,
    Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly z
  /-- Equation (5.15) on normalized exact regular physical representatives. -/
  equation515 : Definition57ExactFNormalizedPhysicalEquation515
    (parameters.definition57ParametersAt i) s penrose
  /-- Covariance of the preceding truncated density under every finite
  coordinate equivalence. -/
  densityInvariant : Definition57RealDensityFinEquivInvariant
    (definition533PreviousTruncatedDensity data decomposition analytic i)
  /-- Integrability of every chart-conjugated regular physical
  equation-(5.32) signed term. -/
  regularIntegrableFamily :
    Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
      (parameters.definition57ParametersAt i) s penrose
      parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data decomposition analytic i)
  /-- Naturality of every unsigned exact-error equation-(5.32)
  realization. -/
  upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
    d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
  /-- Integrability of every unsigned exact-error equation-(5.32) term. -/
  upperIntegrableFamily :
    Definition57ExactFErrorEquation532UpperIntegrableFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
  /-- Genuine summability of the unsigned error orbit at every root
  configuration. -/
  upperOrbitSummable : ∀ z : PaperConfiguration d s, Summable
    (definition511FErrorEquation532UpperOrbitTerm
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily z)

namespace Definition512PhysicalConcreteRecurrenceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {actualAssembly :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}

/-- Specialize the uniform Proposition-5.12 boundary to the pointwise
equation-(5.33) input boundary at `z`. -/
theorem toEquation533Boundary
    (boundary : Definition512PhysicalConcreteRecurrenceBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly)
    (z : PaperConfiguration d s) :
    Definition512Equation533PhysicalConcreteSourceBoundary data decomposition
      analytic i penrose realizations z where
  equation515 := boundary.equation515
  densityInvariant := boundary.densityInvariant
  regularIntegrableFamily := boundary.regularIntegrableFamily
  upperNaturality := boundary.upperNaturality
  upperIntegrableFamily := boundary.upperIntegrableFamily
  upperOrbitSummable := boundary.upperOrbitSummable z

/-- Construct the uniform recurrence boundary from summability of the direct
upper Definition-5.11 class series appearing in equation (5.33).

Nonnegativity and the finite Remark-5.13 permutation fibers convert this
paper-facing class summability into the flattened upper-orbit summability
needed to dominate the actual equation-(5.17) error. -/
def of_upperClassSummable
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z)
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      (parameters.definition57ParametersAt i) s penrose)
    (densityInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable : ∀ z : PaperConfiguration d s,
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations
        upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity
            data decomposition analytic i)
          densityInvariant)
        upperIntegrableFamily z) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources penrose
        unsignedBlocks realizations actualAssembly where
  sourceAssembly := sourceAssembly
  equation515 := equation515
  densityInvariant := densityInvariant
  regularIntegrableFamily := regularIntegrableFamily
  upperNaturality := upperNaturality
  upperIntegrableFamily := upperIntegrableFamily
  upperOrbitSummable z :=
    definition511FErrorEquation532UpperOrbitTerm_summable_of_upperSummable
      (parameters.definition57ParametersAt i) s realizations upperNaturality
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
        (definition533PreviousTruncatedDensity
          data decomposition analytic i)
        densityInvariant)
      upperIntegrableFamily parameters.epsilon_positive z
      (upperClassSummable z)

/-- The uniform boundary proves that the actual recurrence-error series has
the named error as its genuine sum at every root configuration. -/
theorem actualError_hasSum
    (boundary : Definition512PhysicalConcreteRecurrenceBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly)
    (z : PaperConfiguration d s) :
    HasSum
      (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations actualAssembly z)
      (definition512PhysicalActualError decomposition analytic compatibility
        realBoundary i family sources unsignedBlocks realizations
          actualAssembly z) :=
  definition512PhysicalActualError_hasSum (boundary.sourceAssembly z)

end Definition512PhysicalConcreteRecurrenceBoundary

/-! ## Proposition 5.12 -/

/-- **Proposition 5.12 (recurrence formula for the truncated
correlation).**  At every positive layer `ell = i + 1`, for every positive
root number `s` and every root configuration `z_s`, equation (5.33) holds
with the source-derived actual equation-(5.17) error, and that same error is
bounded by the unsigned Definition-5.11 error-class sum.

This theorem is conditional on the explicit uniform boundary above.  It does
not claim that the geometric and analytic boundary data have already been
constructed. -/
theorem proposition512_physicalRecurrence
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    (_dimensionAtLeastTwo : 2 ≤ d)
    (_rootNumberPositive : 1 ≤ s)
    (boundary : Definition512PhysicalConcreteRecurrenceBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly) :
    ∀ z : PaperConfiguration d s,
      (definition533TargetTruncatedCorrelation
          data decomposition analytic i s z =
        (∑' moleculeClass : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FEquation532PhysicalChartedSignedTerm
            (parameters.definition57ParametersAt i) s boundary.equation515
            parameters.epsilon parameters.positiveLayerWidth
            (definition533PreviousTruncatedDensity
              data decomposition analytic i)
            boundary.densityInvariant boundary.regularIntegrableFamily
            moleculeClass z) +
          definition512PhysicalActualError decomposition analytic compatibility
            realBoundary i family sources unsignedBlocks realizations
              actualAssembly z) ∧
        |definition512PhysicalActualError decomposition analytic compatibility
            realBoundary i family sources unsignedBlocks realizations
              actualAssembly z| ≤
          ∑' moleculeClass : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition511FErrorEquation532UpperTerm
              (parameters.definition57ParametersAt i) s realizations
              boundary.upperNaturality
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
                (definition533PreviousTruncatedDensity
                  data decomposition analytic i)
                boundary.densityInvariant)
              boundary.upperIntegrableFamily
              moleculeClass z := by
  intro z
  exact proposition512_physicalRecurrence_pointwise _dimensionAtLeastTwo
    _rootNumberPositive (boundary.sourceAssembly z)
      (boundary.toEquation533Boundary z)

end

end Boltzmann.HardSphere
