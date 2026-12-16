module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootBroadReindexingProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorCanonicalBridgeDownstream
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalActualErrorFiniteSummabilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalOrbitAssembly

/-!
# Broad physical orbit assembly from paper-root class-first provenance

The two paper-root class-first boundaries now construct the complete broad
integrated normalized-tail reindexing boundary.  This module carries that
provenance through the next genuine equation-(5.39) consumer.

The support-aware regular bridge identifies the original integrated regular
source with the flattened regular post-`L1` orbit.  The broad reindexing
boundary independently identifies its regular class-first series with that
same original source, so no broad-placement coverage premise is introduced.
On the actual branch, the common broad boundary supplies the canonical
source-tail marginal bridges, and finiteness supplies summability of the
flattened physical actual-error orbit.

The result is the existing physical orbit-assembly boundary at one paper
root.  It removes an explicit reindexing boundary, the generic regular
fixed-class bridge family, the actual source-tail marginal family, and a
separate actual-orbit summability premise.  Regular post-`L1` summability is
taken unchanged from the support-aware regular bridge.  The supplied generic
physical actual-error Tonelli assembly and all remaining support-aware
regular source data are unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem paperRootBroadRegularClassFirstShifted_eq_flattenedPostL1Orbit
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index := by
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          (∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) =
        parameters.epsilon ^ (s * (d - 1)) *
          (∑' n : ℕ,
            ∑' definition511Class : Definition511F
                (parameters.definition57ParametersAt i) (i.1 + 1) s,
              definition537PhysicalRegularNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  n definition511Class) := by
      rw [reindexing.regular_ambientFirst_eq_classFirstShifted]
    _ = parameters.epsilon ^ (s * (d - 1)) *
          (∑' n : ℕ,
            definition48InverseFactorialReal n *
              ∫ tail,
                definition537PhysicalRegularEquation517SourceTailValue
                  data i family sources (paperConfigurationToConfiguration z)
                    n tail ∂volume) := by
      congr 1
      apply tsum_congr
      intro n
      calc
        (∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition537PhysicalRegularNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                n definition511Class) =
            definition48InverseFactorialReal n *
              definition537PhysicalRegularIntegratedSubsetBranch
                data i family sources (paperConfigurationToConfiguration z)
                  n :=
          (definition537_inverseFactorial_mul_regularIntegratedSubsetBranch_eq_normalized
            data i family sources (paperConfigurationToConfiguration z) n
              (reindexing.integration n)
              (reindexing.regularCovariance n)).symm
        _ = definition48InverseFactorialReal n *
              (∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
                  n (i.1 + 1) s (parameters.definition57ParametersAt i),
                ∫ tail,
                  definition537PhysicalRegularEquation517SourceTailTerm
                    data i family sources (paperConfigurationToConfiguration z)
                      n indexed tail ∂volume) :=
          ((reindexing.integration n)
            |>.inverseFactorial_mul_regularIntegralSeries_eq_integratedSubsetBranch).symm
        _ = definition48InverseFactorialReal n *
              ∫ tail,
                definition537PhysicalRegularEquation517SourceTailValue
                  data i family sources (paperConfigurationToConfiguration z)
                    n tail ∂volume := by
          rw [(reindexing.integration n)
            |>.integral_regularSourceTailValue_eq_tsum_integral]
    _ = _ := regularBridge.regularSourceSeries_eq_flattenedPostL1Orbit

/-- The support-aware paper-root regular source bridge and the paper-root
actual class-first boundary construct the existing physical equation-(5.39)
orbit assembly for the generic source-derived actual-error orbit.

The common broad reindexing boundary is derived internally from
`regularBridge.classFirst` and `actualClassFirst`.  The regular branch is
connected through the original integrated regular source, while the actual
source-tail marginal family and flattened-orbit summability are derived from
the supplied physical Tonelli assembly and finite error-class orbit. -/
theorem definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst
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
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z)) :
    Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
      analytic compatibility realBoundary i s penrose
        (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations actualAssembly) z := by
  let reindexing :
      Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
        data i family sources (paperConfigurationToConfiguration z) :=
    Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRoot
      regularBridge.classFirst actualClassFirst
  let sourceTailMarginal :=
    definition538PhysicalActualErrorSourceTailMarginalBridgeFamily_of_sourceCoherentReindexing
      sources unsignedBlocks
        (definition536Equation517PhysicalActualErrorSectorBoundaryFamilyOfMajorants
          actualAssembly.physicalErrorMajorants)
      z reindexing
  let actualBridge :
      Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary data
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations actualAssembly z :=
    definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit
      (decomposition := decomposition) (analytic := analytic)
      (compatibility := compatibility) (realBoundary := realBoundary)
      (realizations := realizations) (assembly := actualAssembly)
      reindexing sourceTailMarginal
  refine
    { regularPostL1Orbit_summable :=
        regularBridge.flattenedTargetOrbit_summable
      actualOrbit_summable := actualBridge.orbit_summable
      equation539 := ?_ }
  calc
    definition533TargetTruncatedCorrelation data decomposition analytic i s z =
        parameters.epsilon ^ (s * (d - 1)) *
          ((∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) +
          ∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) := by
      unfold definition533TargetTruncatedCorrelation
      exact reindexing.currentLayerCorrelation_eq_classFirstShifted
        decomposition analytic compatibility realBoundary
    _ = parameters.epsilon ^ (s * (d - 1)) *
          (∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalRegularShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) +
        parameters.epsilon ^ (s * (d - 1)) *
          (∑' definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k) := by
      rw [mul_add]
    _ = (∑' index : Definition511FRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            index) +
        ∑' index : Definition511FErrorRemark513OrbitIndex
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorOrbit decomposition analytic
            compatibility realBoundary i family sources unsignedBlocks
              realizations actualAssembly z index := by
      rw [paperRootBroadRegularClassFirstShifted_eq_flattenedPostL1Orbit
        reindexing regularBridge,
        actualBridge.outerClassFirstShifted_eq_flattenedPhysicalActualErrorOrbit]

end

end Boltzmann.HardSphere
