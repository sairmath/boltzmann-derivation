module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorNormalizationResidualProvenance

/-!
# Actual-error class-first boundary from retained-operator conjugacy

The paper-root actual-error class-first constructor requires a full-tail
normalization residual for every honest retained placement.  The concrete
normalization provenance fixes the canonical orbit permutation to the
identity and derives that residual from one retained-operator conjugacy
equality, permutation invariance of the preceding truncated sector, and the
positive/signed compatibility bridge.  This file wires that exact generated
provenance into the finite-error-class constructor.

This endpoint does not construct canonical joint measurability, integrability
of the canonical norm marginal, or support-conditional covariance between
admissible tail subsets.  Those remain explicit inputs.  In particular, no
infinite tail-count interchange or unsigned replacement of a signed norm is
introduced here.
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

/-- Construct the paper-root actual-error class-first boundary directly from
the generated normalization transport's retained-operator conjugacy.  The
full-tail residual is derived placement by placement; it is not an additional
independent premise. -/
theorem of_paperRoot_canonicalJointL1_retainedOperatorConjugacy_finiteErrorClasses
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
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility :
      Definition48GrandCanonicalPositiveSignedCompatibility data)
    (covariance : ∀ n,
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources (paperConfigurationToConfiguration z) n) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply of_paperRoot_canonicalJointL1_fullTailNormalization_finiteErrorClasses
    assembly z canonicalJointMeasurable canonicalNormMarginalIntegrable
  · intro definition511Class support k subset placement
    exact
      (operatorConjugacy definition511Class support k subset placement)
        |>.toFullTailNormalizationResidualBoundary sectorInvariant compatibility
  · exact covariance

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
