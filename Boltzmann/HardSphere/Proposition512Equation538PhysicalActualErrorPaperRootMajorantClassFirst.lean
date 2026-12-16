module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPermutationEquivariantClassFirst

/-!
# Paper-root majorant input gives the physical actual-error class-first boundary

For every exact-error class, physical support, and excess-tail size, the exact
paper-root supported majorant now reduces identity-canonical full-tail `L1` to
two literal full-product inputs: strong almost-everywhere measurability of the
source and integrability of the exact majorant pullback.  Feeding the resulting
family of identity-canonical `L1` facts into the existing permutation transport
constructs the complete finite-error-class boundary.

The first endpoint uses selected truncated-dynamics permutation equivariance.
The second is its first-positive-layer sibling.  Neither endpoint assumes
subset covariance, preceding-sector invariance, or positive/signed
compatibility independently.  Literal-source `AEStronglyMeasurable`, exact
majorant full-product `Integrable`, and retained-operator conjugacy remain
explicit and are not constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

/-- Exact paper-root majorant control supplies identity-canonical full-tail
`L1` class by class; dynamics equivariance and Definition-4.8 provenance then
generate all permutation-invariance, subset-covariance, and positive/signed
compatibility inputs of the class-first constructor. -/
theorem
    of_paperRoot_sourceMeasurable_majorantIntegrable_retainedOperatorConjugacy_permutationEquivariant_finiteErrorClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (sourceMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      AEStronglyMeasurable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) =>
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
                  (1 : NonrootLinePermutation
                    (definition538PhysicalActualErrorNormalizedAnchor
                      definition511Class support k).representative.1)⟩
            fullTail)
        volume)
    (majorantIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) =>
          definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
            assembly definition511Class support k
            (fun full =>
              |definition536PreviousSignedSectorDensity data i
                (s + (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)) full|)
            ((definition51FullConfigurationEquiv d
              (s + (definition537Definition511FErrorParticleCount
                definition511Class - s + k))).symm
              (Boltzmann.Statistical.appendConfiguration
                (paperConfigurationToConfiguration z) fullTail)))
        volume)
    (operatorConjugacy :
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
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement)
    (dynamicsEquivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply
    of_paperRoot_permutationEquivariant_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_automaticPositiveSigned_finiteErrorClasses
      assembly z _ operatorConjugacy dynamicsEquivariance
  intro definition511Class support k
  exact
    definition538PhysicalActualErrorIdentityCanonicalFullTail_integrable_of_paperRootMajorant
      assembly z definition511Class support k
      (sourceMeasurable definition511Class support k)
      (majorantIntegrable definition511Class support k)

/-- At the first positive paper layer, the same literal-source and exact
majorant inputs construct the class-first boundary without a global dynamics
equivariance premise. -/
theorem
    of_paperRoot_firstLayer_sourceMeasurable_majorantIntegrable_retainedOperatorConjugacy_finiteErrorClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (firstLayer : i.1 = 0)
    (sourceMeasurable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      AEStronglyMeasurable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) =>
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
                  (1 : NonrootLinePermutation
                    (definition538PhysicalActualErrorNormalizedAnchor
                      definition511Class support k).representative.1)⟩
            fullTail)
        volume)
    (majorantIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) =>
          definition538PhysicalActualErrorIdentityCanonicalPaperRootSupportedMajorant
            assembly definition511Class support k
            (fun full =>
              |definition536PreviousSignedSectorDensity data i
                (s + (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)) full|)
            ((definition51FullConfigurationEquiv d
              (s + (definition537Definition511FErrorParticleCount
                definition511Class - s + k))).symm
              (Boltzmann.Statistical.appendConfiguration
                (paperConfigurationToConfiguration z) fullTail)))
        volume)
    (operatorConjugacy :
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
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply
    of_paperRoot_firstLayer_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_automaticPositiveSigned_finiteErrorClasses
      assembly z firstLayer _ operatorConjugacy
  intro definition511Class support k
  exact
    definition538PhysicalActualErrorIdentityCanonicalFullTail_integrable_of_paperRootMajorant
      assembly z definition511Class support k
      (sourceMeasurable definition511Class support k)
      (majorantIntegrable definition511Class support k)

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
