module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPhysicalMajorantTonelliBridge

/-!
# Tonelli paper-root physical actual-error post-L1 assembly

This is the preferred support-aware equation-(5.38) assembly.  It keeps the
explicit realized-support, support-only majorant, and optional full-flow
layers, while the multi-preimage Tonelli bridge removes the older global
support-injectivity premise.  The remaining retained-lift, chart,
integrability, and integral-series inputs stay explicit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Preferred support-injectivity-free assembly -/

/-- Tonelli sibling of the paper-root assembly.  It keeps the same explicit
realized-support, support-only majorant, and full-flow split, while replacing
the older support-injectivity bridge by the one-field retained-lift bridge. -/
structure Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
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
    Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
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

namespace Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary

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

/-- Derive the fine post-`L1` constructor without a support-injectivity
premise. -/
theorem toActualErrorPostL1ConstructorBoundary
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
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

/-- The preferred support-aware endpoint: the current equation-(5.38)
actual-error boundary, with explicit paper-root support and without global
support injectivity of the prescribed flow. -/
theorem toActualErrorPostL1Boundary
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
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

end Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary

end

end Boltzmann.HardSphere
