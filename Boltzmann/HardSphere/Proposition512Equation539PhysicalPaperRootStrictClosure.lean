module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootGlobalIdentityClosure
public import Boltzmann.HardSphere.Remark513Equation534UpperSummability

/-!
# Strict paper-root closure of equation (5.39)

This module combines the support-aware regular and actual source-to-orbit
bridges with the paper's direct unsigned Definition-5.11 error-class
summability boundary.  Equation (5.34) derives summability of the flattened
unsigned upper orbit, so no raw orbit-summability premise is added.

The global equation-(5.39) identity then follows from the exact physical
source split and the two branch equalities.  The direct endpoint enters the
existing conditional equation-(5.33) theorem without changing its equation-
(5.15), density-invariance, regular-integrability, upper-naturality, or upper-
integrability inputs.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## The exact upper-summability reduction -/

/-- The direct unsigned Definition-5.11 class series at the same root
configuration derives summability of its complete flattened Remark-5.13
orbit.  The conversion retains the exact chosen normalized representative
and nonroot-permutation fiber from equation (5.34). -/
private theorem upperOrbit_summable_of_upperClassSummable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (z : PaperConfiguration d s)
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant)
        upperIntegrableFamily z) :
    Summable
      (definition511FErrorEquation532UpperOrbitTerm
        (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        upperIntegrableFamily z) :=
  definition511FErrorEquation532UpperOrbitTerm_summable_of_upperSummable
    (parameters.definition57ParametersAt i) s realizations upperNaturality
    (definition533PreviousTruncatedDensity data decomposition analytic i)
    (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      densityInvariant)
    upperIntegrableFamily parameters.epsilon_positive z upperClassSummable

/-! ## Global equation-(5.39) closure -/

/-- The strict regular and actual source-to-orbit bridges, together with the
named direct upper-class summability boundary, construct the committed global
equation-(5.39) closure.  Regular-orbit summability and both branch equalities
come from the two bridges; upper-orbit summability is derived above. -/
theorem definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges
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
    {assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {z : PaperConfiguration d s}
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualBridge :
      Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly z)
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant)
        upperIntegrableFamily z) :
    Definition539PhysicalPaperRootGlobalIdentityClosureBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly penrose upperIntegrableFamily z
          regularBridge.classFirst where
  regularPostL1Orbit_summable := regularBridge.flattenedTargetOrbit_summable
  upperOrbit_summable := upperOrbit_summable_of_upperClassSummable
    upperNaturality densityInvariant upperIntegrableFamily z
      upperClassSummable
  regularShifted_eq_regularPostL1Orbit :=
    regularBridge.classFirstShifted_eq_flattenedPostL1Orbit
  actualAmbientSource_eq_actualOrbit :=
    actualBridge.actualAmbientSource_eq_flattenedPaperRootActualOrbit

/-! ## Private consumer assembly -/

private theorem consumer_of_strictBridges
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
    {assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {z : PaperConfiguration d s}
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualBridge :
      Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly z)
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant)
        upperIntegrableFamily z) :
    Definition512Equation539PhysicalActualErrorPaperRootConsumerBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly penrose upperIntegrableFamily z :=
  (definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges
    regularBridge actualBridge upperNaturality densityInvariant
      upperIntegrableFamily upperClassSummable).toConsumer

/-! ## Conditional equation (5.33) -/

/-- Direct paper-root equation-(5.33) endpoint.  The residual is the actual
equation-(5.17) orbit constructed by the supplied paper-root Tonelli assembly,
and its absolute value is bounded by the direct unsigned equation-(5.32)
Definition-5.11 class series at this same root configuration. -/
theorem definition512Equation533_of_strictPaperRootSourceBridges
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
    {assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {z : PaperConfiguration d s}
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualBridge :
      Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly z)
    (equation515 :
      Definition57ExactFNormalizedPhysicalEquation515
        (parameters.definition57ParametersAt i) s penrose)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s penrose
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant)
        upperIntegrableFamily z) :
    (definition533TargetTruncatedCorrelation
        data decomposition analytic i s z =
      (∑' moleculeClass : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition511FEquation532PhysicalChartedSignedTerm
          (parameters.definition57ParametersAt i) s equation515
          parameters.epsilon parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data decomposition analytic i)
          densityInvariant regularIntegrableFamily moleculeClass z) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family
              sources unsignedBlocks realizations assembly z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic compatibility realBoundary i family sources
            unsignedBlocks realizations assembly z index| ≤
        ∑' moleculeClass : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition511FErrorEquation532UpperTerm
            (parameters.definition57ParametersAt i) s realizations
            upperNaturality
            (definition533PreviousTruncatedDensity data decomposition analytic i)
            (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
              (definition533PreviousTruncatedDensity
                data decomposition analytic i)
              densityInvariant)
            upperIntegrableFamily moleculeClass z := by
  exact
    (consumer_of_strictBridges regularBridge actualBridge upperNaturality
      densityInvariant upperIntegrableFamily
      upperClassSummable).toConditionalEquation533 equation515
        densityInvariant regularIntegrableFamily upperNaturality

end

end Boltzmann.HardSphere
