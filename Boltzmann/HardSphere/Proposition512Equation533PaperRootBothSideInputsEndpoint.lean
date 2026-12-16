module

public import Boltzmann.HardSphere.Proposition512Equation533PaperRootRegularInputsEndpoint
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorMajorantBranchMeasurability

/-!
# Equation (5.33) at one paper root at the first layer, from inputs on both sides

The first-layer endpoint reads reduced inputs on the regular side, but still
took the paper-root actual Tonelli assembly as an opaque input.  That assembly
has a constructor whose majorant condition is one measurability statement per
discarded branch, so this module supplies the endpoint from those inputs too.

The actual assembly is replaced by: the realized-support family, the paper-root
majorants, the full-flow bridge, the Tonelli bridge, the realization chart, the
tail integral boundaries, per-branch measurability of the majorant, and
measurability of the signed actual terms.  The upper integrability family is
shared with the endpoint and the positive/signed compatibility is the one the
dynamics data generates.

This is a change of shape, not a removal of a hypothesis: the replacement
inputs construct the assembly, so the new premise set is at least as strong as
the old one.  What is gained is that both branches of the endpoint now read
inputs at the level at which the operators and measurability conditions are
actually supplied, rather than packaged boundaries.  The displayed conclusion is
the same statement at the constructed assembly.

Proposition 5.12 is not made unconditional.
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
with both branches reading their reduced inputs. -/
theorem definition512Equation533_of_integratedFullFlowL1_paperRootBothSideInputs_firstLayer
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
    {z : PaperConfiguration d s}
    (firstLayer : i.1 = 0)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (term_integrable : ∀ n indexed,
      Integrable
        (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z) n indexed)
        volume)
    (representative : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularClassTailWitness sources
          definition511Class k)
    (regularSupport : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    (regularInvariance : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
        (factorization n))
    (fullOrbit : ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k),
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        (sources
          (s + (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)) (by omega))
        (representative definition511Class k supported).2)
    (rowSummable : ∀ definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Summable fun k : ℕ ↦
        ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources (paperConfigurationToConfiguration z)
          penroseBlock factorization
          (fun localClass localK localSupported ↦
            Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary.of_orderPreservingInvariance
              (representative localClass localK localSupported)
              (regularSupport
                (definition538PhysicalPaperRootRegularNonrootCount
                  localClass + localK))
              (regularInvariance
                (definition538PhysicalPaperRootRegularNonrootCount
                  localClass + localK))
              (fullOrbit localClass localK localSupported))
          definition511Class k‖)
    (supportedPlacementFullFlowL1 :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            (((Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable_orderPreservingInvariance_rowSummable
            penroseBlock factorization term_integrable representative
            regularSupport regularInvariance fullOrbit rowSummable).localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        Definition539PhysicalPaperRootRegularIntegratedFullFlowL1ConstructorBoundary
          (Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable_orderPreservingInvariance_rowSummable
            penroseBlock factorization term_integrable representative
            regularSupport regularInvariance fullOrbit rowSummable) realization definition511Class k supported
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
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (paperRootMajorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport paperRootMajorants)
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          realizations)
    (realization_chart : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ),
      Definition538Equation517ActualErrorTailIntegralBoundary
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow
          M support k))
    (majorantBranchMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ) fiber,
      Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          unsignedBlocks M support k
            ((paperRootMajorants M support k
              (realizedSupport M support k)).discardedBlock fiber
              (fun full ↦ |definition536PreviousSignedSectorDensity data i
                (M.1.data.incidence.lineCount + k) full|))
            output))
    (actualMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (root : MoleculeRootConfiguration d M.1.data) (k : ℕ),
      AEStronglyMeasurable
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          M support root k) volume)
    :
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
                (Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_branchMeasurable
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
            realBoundary realizedSupport paperRootMajorants fullFlow bridge
            realization_chart tail_integrable upperIntegrableFamily
            majorantBranchMeasurable actualMeasurable) z index) ∧
      |∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit
          decomposition analytic
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data
              data)
            realBoundary i family sources unsignedBlocks realizations
              (Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_branchMeasurable
            (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
            realBoundary realizedSupport paperRootMajorants fullFlow bridge
            realization_chart tail_integrable upperIntegrableFamily
            majorantBranchMeasurable actualMeasurable) z index| ≤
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
  definition512Equation533_of_integratedFullFlowL1_paperRootCanonicalInvariance_firstLayer
    firstLayer realization
    (Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.of_termIntegrable_orderPreservingInvariance_rowSummable
    penroseBlock factorization term_integrable representative
    regularSupport regularInvariance fullOrbit rowSummable)
    supportedPlacementFullFlowL1 targetK_eq_zero_of_not_realizedSupport
    truncated_multiplier majorantBoundary tailSummand_aestronglyMeasurable
    canonicalJointMeasurable canonicalNormMarginalIntegrable
    normalizationResidual invariance equation515 regularIntegrableFamily
    upperNaturality upperIntegrableFamily

end

end Boltzmann.HardSphere
