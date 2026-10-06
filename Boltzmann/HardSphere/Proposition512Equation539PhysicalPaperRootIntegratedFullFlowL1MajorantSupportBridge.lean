module

public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsumMajorant
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge

/-!
# Definition 5.39: a norm-majorant integrated FullFlow/L1 support bridge

This module replaces the explicit permutationwise
`Definition538IntegralTsumBoundary` input of the existing support bridge by a
genuine majorant boundary, target-term measurability, and almost-everywhere
norm domination.  It does not construct the majorant and leaves the
off-support target vanishing premise unchanged.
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

/-- Construct the integrated FullFlow/L1 realized-support bridge from a
permutationwise genuine `L1` majorant.  The dependency order of the majorant
is the paper-facing order: class, permutation, tail size, non-root point. -/
noncomputable def
    of_integratedFullFlowL1_canonicalNormalization_finiteClasses_of_norm_le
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
    (integralTsumMajorant :
      ∀ (definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s),
        NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1 →
          ℕ →
            Definition539RegularPostL1OrbitNonrootConfiguration
                (d := d) i definition511Class →
              ℝ)
    (majorantIntegralTsumBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (integralTsumMajorant definition511Class permutation))
    (tailSummand_aestronglyMeasurable :
      ∀ definition511Class permutation k,
        AEStronglyMeasurable
          (fun nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class ↦
            definition539RegularPostL1OrbitTailSummand data i
              realization.toPresentation.artificialPenroseOperator
                definition511Class z permutation k nonroot)
          volume)
    (tailSummand_norm_le_majorant_norm :
      ∀ definition511Class permutation k,
        ∀ᵐ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class ∂volume,
          ‖definition539RegularPostL1OrbitTailSummand data i
              realization.toPresentation.artificialPenroseOperator
                definition511Class z permutation k nonroot‖ ≤
            ‖integralTsumMajorant definition511Class permutation k nonroot‖) :
    Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
      realBoundary i family sources z
        realization.toPresentation.artificialPenroseOperator :=
  of_integratedFullFlowL1_canonicalNormalization_finiteClasses realization
    classFirst supportedPlacementFullFlowL1
      targetK_eq_zero_of_not_realizedSupport
      (fun definition511Class permutation ↦
        Definition538IntegralTsumBoundary.of_norm_le
          (majorantIntegralTsumBoundary definition511Class permutation)
          (tailSummand_aestronglyMeasurable definition511Class permutation)
          (tailSummand_norm_le_majorant_norm definition511Class permutation))

end Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

end

end Boltzmann.HardSphere
