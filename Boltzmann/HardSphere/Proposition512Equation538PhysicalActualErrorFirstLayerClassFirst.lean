module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1SubsetCovarianceClassFirst

/-!
# First-layer physical actual-error class-first construction

At the first positive paper layer, the preceding truncated sector is the
permutation-invariant initial density.  The existing first-layer covariance
theorem therefore supplies the previous-sector permutation-invariance input
of the identity-canonical full-tail `L1` class-first constructor.

This specialization removes only that input.  Identity-canonical full-tail
integrability, retained-operator normalization conjugacy, and positive/signed
compatibility remain explicit.  In particular, it does not infer joint `L1`
from fixed-head tail slices or from an integrated signed marginal, and it does
not assert ambient-coordinate covariance of the retained error operator.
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

/-- Construct the physical actual-error class-first boundary at paper layer
`1` without a separately supplied previous-sector permutation-invariance
boundary.  The hypothesis `i.1 = 0` identifies the zero-based positive-layer
index with that first paper layer. -/
theorem
    of_paperRoot_firstLayer_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_finiteErrorClasses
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
        data i family sources definition511Class support k subset placement)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  exact
    of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_automaticSubsetCovariance_finiteErrorClasses
      assembly z identityCanonicalFullTailIntegrable operatorConjugacy
      (Definition533PreviousTruncatedSectorPermutationInvariant.of_firstLayer
        data i firstLayer)
      compatibility

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
