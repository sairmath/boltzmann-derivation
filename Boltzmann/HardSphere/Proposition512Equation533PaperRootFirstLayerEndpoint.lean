module

public import Boltzmann.HardSphere.Proposition512Equation533PaperRootCanonicalInvarianceEndpoint
public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance

/-!
# Equation (5.33) at one paper root at the first layer

At paper layer `1` the preceding equation-(5.32) density is the zero-layer
ordered product, that is the equation-(1.7) initial density, and its
invariance under finite coordinate equivalences is a theorem.  This module
specializes the canonical-invariance endpoint there, so no density-invariance
premise is supplied.

This is a removal of a hypothesis, not a change of shape: the deleted premise
is discharged by a proved theorem, and every other input is carried through
verbatim.

One caveat is worth stating.  The density invariance occurs inside the
displayed conclusion, as an argument of the equation-(5.32) charted signed
term and of the upper term.  The specialized statement therefore reads with
that specific proof term in place of the former variable.  Proofs of a
proposition are irrelevant in Lean, so this changes no mathematical content,
but the displayed statement is textually the instance at that proof rather
than a statement quantified over it.

Proposition 5.12 is not made unconditional: the regular class-first boundary,
the FullFlow/L1 family, the off-support target vanishing, the
dominated-convergence inputs, the canonical actual `L1` data, and the
Definition-5.7(2c) source invariance all remain.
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

/-- The conditional equation-(5.33) pair at one paper root at paper layer `1`,
with the density-invariance premise discharged. -/
theorem definition512Equation533_of_integratedFullFlowL1_paperRootCanonicalInvariance_firstLayer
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
    (firstLayer : i.1 = 0)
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
          (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
            data decomposition analytic i firstLayer) regularIntegrableFamily moleculeClass z) +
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
              (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
            data decomposition analytic i firstLayer))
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
    equation515
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality
    upperIntegrableFamily


end

end Boltzmann.HardSphere
