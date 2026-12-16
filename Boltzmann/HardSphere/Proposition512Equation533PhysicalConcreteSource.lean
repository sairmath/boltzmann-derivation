module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalConcreteSourceOrbitAssembly

/-!
# Equation (5.33) from the concrete physical equation-(5.17) source

The concrete regular and actual-error source provenance now constructs the
integrated equation-(5.39) boundary consumed by the existing conditional
equation-(5.33) theorem.  This file supplies that construction and derives the
two displayed conclusions of equation (5.33): the exact regular-class sum
plus the actual equation-(5.17) remainder, and the absolute upper bound for
that same remainder.

The remaining assumptions are precisely normalized physical equation-(5.15)
covariance on exact regular representatives, finite-coordinate density
covariance, charted integrability, upper-term naturality, and upper-orbit
summability needed to descend the regular orbit and bound the actual orbit.
The actual remainder is never identified with the signed exact-error Penrose
auxiliary or with the unsigned upper sum.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Remaining equation-(5.32)--(5.34) inputs -/

/-- The exact remaining inputs after construction of the concrete physical
source-orbit assembly.

All fields are proof-valued.  The source assembly passed as an argument
contains the separate regular and actual equation-(5.17) provenance data. -/
structure Definition512Equation533PhysicalConcreteSourceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (z : PaperConfiguration d s) : Prop where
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
  /-- Genuine summability of the complete unsigned error orbit at the
  displayed paper root configuration. -/
  upperOrbitSummable : Summable
    (definition511FErrorEquation532UpperOrbitTerm
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      upperIntegrableFamily z)

namespace Definition512Equation533PhysicalConcreteSourceBoundary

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
  {z : PaperConfiguration d s}

/-! ## The two displayed conclusions of equation (5.33) -/

/-- The concrete equation-(5.17) source proves equation (5.33) once the
remaining equation-(5.15), equation-(5.32), and equation-(5.34) descent and
upper-summability inputs are supplied.

The residual in both conjuncts is the same source-derived physical actual
`O1` orbit. -/
theorem equation533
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
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorOrbit decomposition analytic
            compatibility realBoundary i family sources unsignedBlocks
              realizations actualAssembly z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations actualAssembly z index| ≤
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
  let actualOrbit :=
    definition512Equation533PhysicalActualErrorOrbit decomposition analytic
      compatibility realBoundary i family sources unsignedBlocks realizations
        actualAssembly
  have actualDomination : Definition512Equation533ActualErrorOrbitDomination
      (parameters.definition57ParametersAt i) s realizations
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      boundary.upperIntegrableFamily actualOrbit :=
    definition512Equation533PhysicalActualErrorOrbit_domination decomposition
      analytic compatibility realBoundary i family sources unsignedBlocks
        realizations actualAssembly boundary.upperIntegrableFamily
  have regularOrbitSummable : Summable
      (definition511FEquation532PhysicalChartedOrbitTerm
        (parameters.definition57ParametersAt i) s penrose
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        boundary.regularIntegrableFamily z) :=
    sourceAssembly.toPhysicalOrbitAssemblyBoundary.regularPhysicalOrbit_summable
      boundary.regularIntegrableFamily
  exact definition512Equation533_of_integratedBoundary data decomposition
    analytic i s boundary.equation515 boundary.densityInvariant
      boundary.regularIntegrableFamily realizations boundary.upperNaturality
      boundary.upperIntegrableFamily actualOrbit actualDomination z
      regularOrbitSummable
      boundary.upperOrbitSummable
      (sourceAssembly.toIntegratedBoundary boundary.regularIntegrableFamily)

end Definition512Equation533PhysicalConcreteSourceBoundary

end

end Boltzmann.HardSphere
