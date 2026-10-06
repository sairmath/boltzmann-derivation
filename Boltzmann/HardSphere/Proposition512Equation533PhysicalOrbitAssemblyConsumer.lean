module

public import Boltzmann.HardSphere.Proposition512Equation533PhysicalConcreteSource

/-!
# Equation-(5.33) from the minimal physical-orbit assembly

This module factors the concrete-source consumer at the exact boundary it
uses after source provenance has produced the physical equation-(5.39) orbit
assembly.  Every equation-(5.32) analytic field and the literal source-derived
actual-error orbit are unchanged.

The result is deliberately generic in the provenance of the physical-orbit
assembly.  In particular, the existing concrete source assembly and the
paper-root broad assembly can both feed this consumer without another
route-specific equation-(5.33) wrapper.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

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

/-- Consume the exact physical equation-(5.39) orbit assembly without
requiring its stronger concrete-source provenance bundle.

The existing pointwise boundary retains normalized equation (5.15), density
invariance, regular charted integrability, upper naturality, upper
integrability, and upper-orbit summability.  Domination of the unchanged
source-derived actual-error orbit is the existing physical theorem. -/
theorem equation533_of_physicalOrbitAssembly
    (orbitAssembly :
      Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
        analytic compatibility realBoundary i s penrose
          (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
            compatibility realBoundary i family sources unsignedBlocks
              realizations actualAssembly) z)
    (boundary : Definition512Equation533PhysicalConcreteSourceBoundary data
      decomposition analytic i penrose realizations z) :
    (definition533TargetTruncatedCorrelation
        data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s boundary.equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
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
            (definition533PreviousTruncatedDensity data decomposition analytic i)
            (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              boundary.densityInvariant)
            boundary.upperIntegrableFamily moleculeClass z := by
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
  exact definition512Equation533_of_integratedBoundary data decomposition
    analytic i s boundary.equation515 boundary.densityInvariant
      boundary.regularIntegrableFamily realizations boundary.upperNaturality
      boundary.upperIntegrableFamily actualOrbit actualDomination z
      (orbitAssembly.regularPhysicalOrbit_summable
        boundary.regularIntegrableFamily)
      boundary.upperOrbitSummable
      (orbitAssembly.toIntegratedBoundary boundary.regularIntegrableFamily)

end Definition512Equation533PhysicalConcreteSourceBoundary

end

end Boltzmann.HardSphere
