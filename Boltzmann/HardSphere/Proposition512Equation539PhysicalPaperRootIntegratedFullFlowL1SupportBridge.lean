module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRegularIntegratedFullFlowL1Constructor
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularConcretePenroseTsum
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootBroadOrbitAssembly

/-!
# Definition 5.39: integrated FullFlow/L1 support bridge

This module connects the paper-ordered local FullFlow/L1 constructor to the
existing realized-support bridge and to the literal physical orbit assembly at
one paper root.  It supplies the supported-placement equality, canonical
normalization transport, and finite flattened-orbit summability.

The remaining support-side inputs stay explicit: vanishing away from realized
support and permutationwise integral/tsum compatibility.  Penrose/tsum
compatibility is derived from the finite-whole-fiber property of the concrete
factorized equation-(5.29) realization.  In particular, this module does not
infer termwise vanishing from an aggregate equality and does not assert orbit
constancy.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

/-- Construct the realized-support bridge from the exact local FullFlow,
retained-lift, chart, and fixed-retained L1 data.  Canonical permutation
transport and finite flattened-orbit summability come from the existing
provenance constructor; concrete Penrose/tsum compatibility comes from the
factorized realization's finite complete transport fibers. -/
noncomputable def of_integratedFullFlowL1_canonicalNormalization_finiteClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (classFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (supportedPlacementFullFlowL1 :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
          classFirst realization definition511Class k supported
            sourcePermutation)
    (targetK_eq_zero_of_not_realizedSupport :
      ∀ definition511Class k,
        ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k →
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data i
            realization.toPresentation.artificialPenroseOperator z
              definition511Class k = 0)
    (integralTsumBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition539RegularPostL1OrbitTailSummand data i
            realization.toPresentation.artificialPenroseOperator
              definition511Class z permutation k nonroot)) :
    Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
      realBoundary i family sources z
        realization.toPresentation.artificialPenroseOperator :=
  of_canonicalNormalization_finiteClasses classFirst
    (fun definition511Class k supported sourcePermutation ↦
      (supportedPlacementFullFlowL1 definition511Class k supported
          sourcePermutation).toIntegratedSupportedPlacementBoundary
        |>.to_supportedPlacementFullTail_eq_nonrootPhysical)
    targetK_eq_zero_of_not_realizedSupport
    (fun definition511Class ↦
      realization.definition539RegularPostL1OrbitPenroseTsumCompatibility_of_finiteFiber
        data realBoundary i definition511Class z)
    integralTsumBoundary

end Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

/-- Direct equation-(5.39) consumer at one paper root.  The regular bridge is
constructed from the local FullFlow/L1 data above; the existing paper-root
class-first consumer supplies the literal source-derived actual-error orbit. -/
theorem
    definition512Equation539PhysicalOrbitAssemblyBoundary_of_integratedFullFlowL1_paperRootClassFirst
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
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
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (classFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (supportedPlacementFullFlowL1 :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
          classFirst realization definition511Class k supported
            sourcePermutation)
    (targetK_eq_zero_of_not_realizedSupport :
      ∀ definition511Class k,
        ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k →
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data i
            realization.toPresentation.artificialPenroseOperator z
              definition511Class k = 0)
    (integralTsumBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition539RegularPostL1OrbitTailSummand data i
            realization.toPresentation.artificialPenroseOperator
              definition511Class z permutation k nonroot))
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z)) :
    Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
      analytic compatibility realBoundary i s
        realization.toPresentation.artificialPenroseOperator
        (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations actualAssembly) z := by
  let regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z
          realization.toPresentation.artificialPenroseOperator :=
    Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_integratedFullFlowL1_canonicalNormalization_finiteClasses
      realization classFirst supportedPlacementFullFlowL1
        targetK_eq_zero_of_not_realizedSupport integralTsumBoundary
  exact
    definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst
      regularBridge actualClassFirst

end

end Boltzmann.HardSphere
