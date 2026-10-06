module

public import Boltzmann.HardSphere.Proposition512Equation533PaperRootClassFirstEndpoint
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularConcreteMajorantIntegralTsum

/-!
# Equation (5.33) at one paper root from the concrete regular majorant

The paper-root class-first endpoint of equation (5.33) takes the
permutationwise interchange of the regular tail series with its nonroot
integral as an abstract input.  That input already has a proved reduction: the
concrete factorized equation-(5.29) realization dominates every regular tail
summand by a weighted unsigned majorant, so an `L1` boundary for the majorant,
measurability of the signed summands, and the equation-(5.10) factor
provenance give the interchange.

This module composes the two, so the endpoint reads the dominated-convergence
route the paper actually uses rather than the interchange conclusion.

This is a change of shape of one premise, not a removal of a hypothesis.  The
interchange boundary is replaced by the three inputs of its existing
reduction, all visible named assumptions; every other premise of the endpoint,
including both class-first boundaries and the off-support target vanishing, is
carried through verbatim.  The three replacement inputs together imply the
interchange boundary, so the new premise set is at least as strong as the old
one; what is gained is that they are the concrete data of the
dominated-convergence route rather than its conclusion.  Proposition 5.12 is
not made unconditional.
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

/-- The conditional equation-(5.33) pair at one paper root, with the regular
interchange input replaced by the concrete weighted unsigned majorant of the
supplied factorized realization.

The three replacement inputs are exactly those of
`definition539RegularPostL1OrbitTailSummand_integralTsumBoundary_of_weightedUnsignedMajorant`:
the equation-(5.10) truncated-multiplier provenance, an `L1` boundary for the
weighted unsigned majorant, and measurability of the signed tail summands. -/
theorem definition512Equation533_of_integratedFullFlowL1_paperRootConcreteMajorant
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
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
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
  definition512Equation533_of_integratedFullFlowL1_paperRootClassFirst
    realization regularClassFirst supportedPlacementFullFlowL1
    targetK_eq_zero_of_not_realizedSupport
    (fun definition511Class permutation ↦
      definition539RegularPostL1OrbitTailSummand_integralTsumBoundary_of_weightedUnsignedMajorant
        data i realization definition511Class z permutation
        (truncated_multiplier definition511Class permutation)
        (majorantBoundary definition511Class permutation)
        (tailSummand_aestronglyMeasurable definition511Class permutation))
    actualClassFirst equation515 densityInvariant regularIntegrableFamily
    upperNaturality upperIntegrableFamily

end

end Boltzmann.HardSphere
