module

public import Boltzmann.HardSphere.Proposition512Equation533DensityTransportNaturality
public import Boltzmann.HardSphere.Proposition512Equation48PositiveSignedCompatibilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1SubsetCovarianceClassFirst

/-!
# Permutation-equivariant physical actual-error class-first construction

Selected truncated-dynamics permutation equivariance propagates the symmetric
equation-(1.7) initial sector through every preceding truncated layer.  The
existing density-transport theorem therefore supplies exactly the local
previous-sector permutation-invariance input used by the physical
actual-error normalization transport.

This module replaces that local premise by the global dynamics-equivariance
boundary already used by the recurrence construction.  The exact
Definition-4.8 provenance theorem also constructs positive/signed
compatibility from the stored flow-integral realizations.  Identity-canonical
full-tail `L1` and retained-operator normalization conjugacy remain explicit.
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

/-- At any positive paper layer, selected truncated-dynamics permutation
equivariance discharges the preceding-sector permutation-invariance input of
the identity-canonical full-tail `L1` class-first constructor. -/
theorem
    of_paperRoot_permutationEquivariant_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_automaticPositiveSigned_finiteErrorClasses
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
    (identityCanonicalFullTailIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) ↦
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
  exact
    of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_finiteErrorClasses
      assembly z identityCanonicalFullTailIntegrable operatorConjugacy
      (dynamicsEquivariance.previousTruncatedSectorPermutationInvariant data i)
      (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)

/-- At the first positive paper layer, both preceding-sector permutation
invariance and positive/signed compatibility are generated from the stored
Definition-4.8 data. -/
theorem
    of_paperRoot_firstLayer_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_automaticPositiveSigned_finiteErrorClasses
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
    (identityCanonicalFullTailIntegrable :
      ∀ (definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition511FErrorPhysicalSupport
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
        (k : ℕ),
      Integrable
        (fun fullTail : Boltzmann.Configuration d
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k) ↦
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
  exact
    of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_finiteErrorClasses
      assembly z identityCanonicalFullTailIntegrable operatorConjugacy
      (Definition533PreviousTruncatedSectorPermutationInvariant.of_firstLayer
        data i firstLayer)
      (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
