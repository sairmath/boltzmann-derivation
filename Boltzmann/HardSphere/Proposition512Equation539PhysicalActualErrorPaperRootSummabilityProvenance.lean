module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitProvenance
public import Boltzmann.HardSphere.Remark513Equation534UpperSummability

/-!
# Upper-summability provenance for the paper-root actual source orbit

The paper-root post-`L1` assembly already bounds the exact actual equation-
(5.17) orbit by the unsigned equation-(5.32) orbit on the same dependent
Remark-5.13 index.  Equation (5.34) converts direct Definition-5.11 upper-
class summability at the same root configuration into summability of that
flattened upper orbit.  Consequently, flattened actual-orbit summability is
not an independent analytic input once the paper's direct upper-class
summability boundary is available.

The constructor below preserves the existing ambient-bridge API.  It combines
the source-tail-marginal provenance constructor with this summability
reduction, without using the ambient source-to-orbit identity being built.
No coverage, full-flow inhabitant, positivity, or unconditional upper-series
estimate is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- Direct upper-class summability at the same root configuration implies
summability of the exact paper-root physical actual-error orbit.

The proof first applies equation (5.34) to the unsigned upper orbit and then
uses the post-`L1` assembly's actual-to-upper domination.  It does not use a
source-to-orbit equality. -/
theorem
    definition512Equation533PhysicalActualErrorPaperRootOrbit_summable_of_upperClassSummable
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
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (z : PaperConfiguration d s)
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        densityInvariant upperIntegrableFamily z) :
    Summable
      (definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
        analytic compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z) := by
  have upperOrbitSummable : Summable
      (definition511FErrorEquation532UpperOrbitTerm
        (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        upperIntegrableFamily z) :=
    definition511FErrorEquation532UpperOrbitTerm_summable_of_upperSummable
      (parameters.definition57ParametersAt i) s realizations upperNaturality
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      densityInvariant upperIntegrableFamily parameters.epsilon_positive z
        upperClassSummable
  let postL1 : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks assembly.realizedSupport
            assembly.paperRootMajorants assembly.fullFlow)
        realizations :=
    assembly.toActualErrorPostL1Boundary decomposition analytic compatibility
      realBoundary
  have postL1OrbitSummable :=
    Definition512Equation533ActualErrorOrbitSummable.of_postL1Actual
      (parameters.definition57ParametersAt i) s realizations
      (definition538Equation517PostL1ActualOutput
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks assembly.realizedSupport
            assembly.paperRootMajorants assembly.fullFlow))
      (definition533PreviousTruncatedDensity data decomposition analytic i)
      postL1.postL1ActualOutput_domination
      postL1.postL1ActualOutput_integrableFamily upperIntegrableFamily
      parameters.epsilon_positive z upperOrbitSummable
  change Definition512Equation533ActualErrorOrbitSummable
    (definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
      analytic compatibility realBoundary i family sources unsignedBlocks
        realizations assembly) z
  convert postL1OrbitSummable using 1
  funext root index
  unfold definition512Equation533PhysicalActualErrorPaperRootOrbit
  unfold definition512Equation533PostL1ActualErrorOrbit
  congr

/-- Construct the existing actual ambient bridge from source-tail-marginal
provenance and the direct upper-class summability boundary.

The earlier provenance constructor derives the local orbit and empty-
retained-support fields.  The theorem above fills flattened actual-orbit
summability, so callers do not supply that redundant field separately. -/
noncomputable def
    definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_upperClassSummable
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
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow)
          z definition511Class support k)
    (upperNaturality :
      Definition57ExactFErrorEquation532UpperNaturalityFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity
          data decomposition analytic i))
    (upperClassSummable :
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        densityInvariant upperIntegrableFamily z) :
    Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z :=
  definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges
    classFirst sourceTailMarginal
      (definition512Equation533PhysicalActualErrorPaperRootOrbit_summable_of_upperClassSummable
        decomposition analytic compatibility realBoundary i family sources
          unsignedBlocks realizations assembly upperNaturality densityInvariant
            upperIntegrableFamily z upperClassSummable)

end

end Boltzmann.HardSphere
