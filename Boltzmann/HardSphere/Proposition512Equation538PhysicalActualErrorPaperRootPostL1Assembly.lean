module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPhysicalMajorantBridge

/-!
# Paper-root physical actual-error post-L1 assembly

This compatibility assembly consumes explicit realized support and the
support-only paper-root majorants.  Separate full-flow bridges adapt them to
the existing equation-(5.38) sector, after which the established physical
majorant bridge derives the fixed-tail equation-(5.17)--equation-(5.32)
identity and the existing constructor derives the equation-(5.35) majorant
series.

This module retains the older support-injective physical bridge.  The
support-injectivity-free Tonelli assembly is provided separately.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Support-aware sibling of the strict physical post-`L1` assembly.  The
paper-root support and minimal majorant data are fields in their own right;
full-flow data are present only because the retained downstream bridge still
uses the existing full-flow sector API. -/
structure Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Type where
  realizedSupport :
    Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
      sources
  paperRootMajorants :
    Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
      sources unsignedBlocks
  fullFlow :
    Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
      realizedSupport paperRootMajorants
  bridge :
    Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
      data i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow)
        realizations
  realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
    (realizations M).flow.dynamics.labels =
      remark513PhysicalNormalizedLineLabeling M.1 support.1
  tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
    Definition538Equation517ActualErrorTailIntegralBoundary
      (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks realizedSupport paperRootMajorants fullFlow
        M support k)
  nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow)
        M support root)

namespace Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-- The support-aware assembly produces the existing fine post-`L1`
constructor boundary. -/
theorem toActualErrorPostL1ConstructorBoundary
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks boundary.realizedSupport
            boundary.paperRootMajorants boundary.fullFlow)
        realizations := by
  exact boundary.bridge.toActualErrorPostL1ConstructorBoundary
    compatibility realBoundary boundary.realization_chart
      boundary.tail_integrable boundary.nonroot_integral_tsum

/-- Hence the support-aware assembly reaches the current coarse equation-
(5.38) actual-error boundary without assuming a broad complement-fiber
enumeration. -/
theorem toActualErrorPostL1Boundary
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1Boundary
      data decomposition analytic i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks boundary.realizedSupport
            boundary.paperRootMajorants boundary.fullFlow)
        realizations := by
  exact
    (boundary.toActualErrorPostL1ConstructorBoundary
      compatibility realBoundary).toActualErrorPostL1Boundary
        compatibility realBoundary

end Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary

end

end Boltzmann.HardSphere
