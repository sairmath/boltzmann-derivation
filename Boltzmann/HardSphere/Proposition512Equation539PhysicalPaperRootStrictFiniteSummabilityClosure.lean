module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootGlobalIdentityClosure
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Strict paper-root closure from finite Definition-5.11 summability

The exact Definition-5.11 error quotient is finite.  Since every nonroot
permutation fiber is finite too, the complete flattened upper orbit is finite
and hence summable without naturality or density-invariance data.  This gives
the minimal strict paper-root equation-(5.39) closure from the two source
bridges and the integrable upper family.

For the conditional equation-(5.33) consumer, naturality and density
invariance still identify the flattened orbit with the direct equation-(5.32)
class sum.  Its adapter therefore retains those inputs exactly while removing
only the former explicit upper-class summability argument.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Global equation-(5.39) closure -/

/-- Construct the strict global paper-root equation-(5.39) closure from only
the two source bridges and the upper integrable family.  The exact
Definition-5.11 quotient and each dependent nonroot-permutation fiber are
finite, so the complete flattened upper orbit is summable directly. -/
theorem definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass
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
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition539PhysicalPaperRootGlobalIdentityClosureBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly penrose upperIntegrableFamily z
          regularBridge.classFirst := by
  letI : Finite
      (Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
    definition511FError_finite
  exact
    { regularPostL1Orbit_summable :=
        regularBridge.flattenedTargetOrbit_summable
      upperOrbit_summable := Summable.of_finite
      regularShifted_eq_regularPostL1Orbit :=
        regularBridge.classFirstShifted_eq_flattenedPostL1Orbit
      actualAmbientSource_eq_actualOrbit :=
        actualBridge.actualAmbientSource_eq_flattenedPaperRootActualOrbit }

/-! ## Conditional equation (5.33) -/

/-- The strict paper-root conditional equation-(5.33) endpoint with its
fixed-root equation-(5.32) upper-class summability discharged by finiteness of
the exact Definition-5.11 quotient.  Every analytic and physical input of the
older endpoint is retained. -/
theorem definition512Equation533_of_strictPaperRootSourceBridges_finiteUpperClass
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
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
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
    (definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass
      regularBridge actualBridge upperIntegrableFamily).toConsumer
      |>.toConditionalEquation533 equation515 densityInvariant
        regularIntegrableFamily upperNaturality

end

end Boltzmann.HardSphere
