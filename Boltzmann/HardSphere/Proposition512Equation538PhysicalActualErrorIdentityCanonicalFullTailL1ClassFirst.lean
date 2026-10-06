module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorOperatorConjugacyClassFirst

/-!
# Actual-error class-first boundary from identity-canonical full-tail L1

The generated retained-operator normalization sends every honest actual-error
placement to the identity permutation of the canonical normalized anchor.
Consequently the operator-conjugacy endpoint does not need separate joint
measurability and norm-marginal `L1` inputs for every canonical permutation.
It is enough to supply full-tail integrability for the single identity
canonical placement at each error class, physical support, and tail count.

The proof first transports that identity-placement integrability to every
canonical placement by the existing exact root-fixed normalization residual.
The measure-preserving head-tail configuration equivalence then recovers joint
integrability, hence both joint `AEStronglyMeasurable` and integrability of the
nonnegative norm marginal.  These are passed to the existing class-first
constructor without changing its covariance, sector-invariance, or
positive/signed compatibility inputs.

This module does not construct identity-canonical full-tail integrability.
The paper-root assembly supplies only fixed-head tail slices; its nonroot
integral-`tsum` boundary controls norms of signed tail marginals, not the
iterated integral of the pointwise norm.  Source-coherent Fubini consumes
full-tail integrability rather than producing it, and obtaining it from the
broad reindexing boundary would be circular because that boundary is itself
assembled from the present actual-error class-first output.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem configurationHeadTail_jointL1_of_fullTailIntegrable
    {d q k : ℕ}
    (integrand : Boltzmann.Configuration d (q + k) → ℝ)
    (integrable : Integrable integrand volume) :
    AEStronglyMeasurable
        (fun parts : Boltzmann.Configuration d q ×
            Boltzmann.Configuration d k ↦
          integrand
            (Boltzmann.Statistical.appendConfiguration parts.1 parts.2))
        ((volume : Measure (Boltzmann.Configuration d q)).prod
          (volume : Measure (Boltzmann.Configuration d k))) ∧
      Integrable
        (fun head : Boltzmann.Configuration d q ↦
          ∫ tail : Boltzmann.Configuration d k,
            ‖integrand
              (Boltzmann.Statistical.appendConfiguration head tail)‖ ∂volume)
        volume := by
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d q)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin q ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d k)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin k ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  let split := definition538ConfigurationHeadTailMeasurableEquiv d q k
  let transported : Boltzmann.Configuration d q ×
      Boltzmann.Configuration d k → ℝ :=
    fun parts ↦ integrand (split.symm parts)
  have transported_integrable : Integrable transported
      ((volume : Measure (Boltzmann.Configuration d q)).prod
        (volume : Measure (Boltzmann.Configuration d k))) := by
    exact
      ((measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
          d q k).symm
        |>.integrable_comp_emb split.symm.measurableEmbedding
          (g := integrand)).2 integrable
  constructor
  · simpa only [transported, split,
      definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      Boltzmann.Statistical.configurationAppendEquiv_apply] using
      transported_integrable.aestronglyMeasurable
  · simpa only [transported, split,
      definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      Boltzmann.Statistical.configurationAppendEquiv_apply] using
      transported_integrable.integral_norm_prod_left

namespace Definition538PhysicalPaperRootActualErrorClassFirstBoundary

/-- Construct the paper-root actual-error class-first boundary from the exact
full-tail `L1` residual at only the identity canonical placement.  Retained
operator conjugacy generates every other placement from that one residual;
there is no independent quantification over canonical permutations. -/
theorem of_paperRoot_identityCanonicalFullTailL1_retainedOperatorConjugacy_finiteErrorClasses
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
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility :
      Definition48GrandCanonicalPositiveSignedCompatibility data)
    (covariance : ∀ n,
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources (paperConfigurationToConfiguration z) n) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  have canonicalFullTailIntegrable :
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
                  permutation⟩
            fullTail)
        volume := by
    intro definition511Class support k permutation
    let subset :=
      definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        definition511Class (by omega)
    let placement :=
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber permutation
    let residual :=
      (operatorConjugacy definition511Class support k subset placement)
        |>.toFullTailNormalizationResidualBoundary (z := z)
          sectorInvariant compatibility
    have residualPermutation : residual.canonicalPermutation = 1 := by
      rfl
    have residualCanonicalIntegrable : Integrable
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
                  residual.canonicalPermutation⟩
            fullTail)
        volume := by
      simpa only [residualPermutation] using
        identityCanonicalFullTailIntegrable definition511Class support k
    obtain ⟨jointMeasurable, normMarginalIntegrable⟩ :=
      configurationHeadTail_jointL1_of_fullTailIntegrable
        (fun fullTail : Boltzmann.Configuration d
            ((definition537Definition511FErrorParticleCount
              definition511Class - s) + k) ↦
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
                  residual.canonicalPermutation⟩
            fullTail)
        residualCanonicalIntegrable
    simpa only [subset, placement] using
      Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1
        assembly z definition511Class support k subset placement residual
          jointMeasurable normMarginalIntegrable
  have canonicalJointL1 :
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
            (volume : Measure (Boltzmann.Configuration d k))) ∧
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
          volume := by
    intro definition511Class support k permutation
    exact configurationHeadTail_jointL1_of_fullTailIntegrable _
      (canonicalFullTailIntegrable definition511Class support k permutation)
  exact
    of_paperRoot_canonicalJointL1_retainedOperatorConjugacy_finiteErrorClasses
      assembly z
      (fun definition511Class support k permutation ↦
        (canonicalJointL1 definition511Class support k permutation).1)
      (fun definition511Class support k permutation ↦
        (canonicalJointL1 definition511Class support k permutation).2)
      operatorConjugacy sectorInvariant compatibility covariance

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
