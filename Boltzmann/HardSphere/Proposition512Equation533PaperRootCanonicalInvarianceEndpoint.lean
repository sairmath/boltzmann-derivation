module

public import Boltzmann.HardSphere.Proposition512Equation533PaperRootConcreteMajorantEndpoint
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst
public import Boltzmann.HardSphere.Definition537OrderPreservingSourceInvariance

/-!
# Equation (5.33) at one paper root from canonical data and the 5.7(2c) invariance

The paper-root endpoint still took the actual-error class-first boundary as an
opaque input.  That boundary has a full provenance constructor: canonical
joint-`L1` measurability, integrability of the canonical norm marginals,
full-tail normalization residuals, finiteness of the Definition-5.11 error
quotient, and the support-conditional subset covariance construct all three of
its fields.  The covariance input in turn was reduced, over the preceding
commits, to one Definition-5.7(2c) invariance of the retained actual-error
source operator.

This module composes those, so the actual side of the endpoint reads canonical
`L1` data plus that single invariance.  It is the first place where the
equation-(5.37) covariance line is wired into the equation-(5.33) endpoint.

This is a change of shape, not a removal of a hypothesis.  The replacement
inputs together imply the class-first boundary, so the new premise set is at
least as strong as the old one; every regular premise is carried through
verbatim, and Proposition 5.12 is not made unconditional.  The invariance is
still a visible named assumption and is not proved anywhere.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- The conditional equation-(5.33) pair at one paper root, with the
actual-error class-first boundary replaced by its canonical provenance inputs
and the Definition-5.7(2c) source invariance.

The regular side is unchanged from the concrete-majorant endpoint it delegates
to, including its three dominated-convergence inputs. -/
theorem definition512Equation533_of_integratedFullFlowL1_paperRootCanonicalInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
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
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (regularClassFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (supportedPlacementFullFlowL1 :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((regularClassFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
          regularClassFirst realization definition511Class k supported
            sourcePermutation)
    (targetK_eq_zero_of_not_realizedSupport :
      ∀ definition511Class k,
        ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k →
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data i
            realization.toPresentation.artificialPenroseOperator z
              definition511Class k = 0)
    (truncated_multiplier : ∀
        (definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1),
      let index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨definition511Class, permutation⟩
      let representative := definition539RegularOrbitExactRepresentative index
      let molecule := definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
      ∀ configuration,
        realization.truncatedFactors.multiplier molecule configuration =
          (realization.associated molecule).moleculeIndicator configuration)
    (majorantBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition539RegularPostL1OrbitWeightedUnsignedMajorant data i
            realization definition511Class z permutation k nonroot))
    (tailSummand_aestronglyMeasurable : ∀ definition511Class permutation k,
      AEStronglyMeasurable
        (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class ↦
          definition539RegularPostL1OrbitTailSummand data i
            realization.toPresentation.artificialPenroseOperator
              definition511Class z permutation k nonroot)
        volume)
    (canonicalJointMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1),
      AEStronglyMeasurable
        (fun parts : Boltzmann.Configuration d
              (definition537Definition511FErrorParticleCount
                definition511Class - s) ×
            Boltzmann.Configuration d k ↦
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class,
              definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)
                definition511Class (by omega),
              (definition538PhysicalActualErrorNormalizedAnchor
                definition511Class support k).permutationToFiber
                  permutation⟩
            (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
        ((volume : Measure (Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s))).prod
          (volume : Measure (Boltzmann.Configuration d k))))
    (canonicalNormMarginalIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1),
      Integrable
        (fun head : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s) ↦
          ∫ tail : Boltzmann.Configuration d k,
            ‖definition537PhysicalActualErrorEquation517SourceTailTerm
              data i family sources (paperConfigurationToConfiguration z)
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              ⟨definition511Class,
                definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                  (definition537Definition511FErrorParticleCount
                    definition511Class - s + k)
                  definition511Class (by omega),
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).permutationToFiber
                    permutation⟩
              (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
        volume)
    (normalizationResidual :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ)
        (subset : Definition537PhysicalErrorAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          definition511Class)
        (placement : Definition537PhysicalErrorTailPlacementFiber subset),
      Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary
        data i family sources z definition511Class support k subset placement)
    (invariance : ∀ n : ℕ,
      Definition536Equation517PhysicalRetainedActualErrorOrderPreservingInvariance
        (sources (s + n) (by omega)))
    (equation515 :
      Definition57ExactFNormalizedPhysicalEquation515
        (parameters.definition57ParametersAt i) s
        realization.toPresentation.artificialPenroseOperator)
    (densityInvariant :
      Definition57RealDensityFinEquivInvariant
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        realization.toPresentation.artificialPenroseOperator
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
            decomposition analytic
              (definition48GrandCanonicalPositiveSignedCompatibility_of_data
                data)
              realBoundary i family sources unsignedBlocks realizations
                assembly z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data
              data)
            realBoundary i family sources unsignedBlocks realizations
              assembly z index| ≤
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
            upperIntegrableFamily moleculeClass z :=
  definition512Equation533_of_integratedFullFlowL1_paperRootConcreteMajorant
    realization regularClassFirst supportedPlacementFullFlowL1
    targetK_eq_zero_of_not_realizedSupport truncated_multiplier
    majorantBoundary tailSummand_aestronglyMeasurable
    (Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_paperRoot_canonicalJointL1_fullTailNormalization_finiteErrorClasses
      (unsignedBlocks := unsignedBlocks) assembly z canonicalJointMeasurable
      canonicalNormMarginalIntegrable normalizationResidual
      (fun n ↦
        Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary.of_orderPreservingInvariance
          (invariance n)))
    equation515 densityInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily

end

end Boltzmann.HardSphere
