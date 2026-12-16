module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupportedFactorization
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance

/-!
# Full-product majorant integrability for physical actual-error sources

Definition 1.6(7) bounds the absolute value of an actual-error operator by
the corresponding unsigned operator applied to the absolute value of its
input.  On one complete configuration carrier, genuine integrability of that
majorant therefore implies integrability of the actual source as soon as the
literal actual source is strongly measurable.

This file records that reduction first for the supported Definition-5.10
paper-root boundary, then for one literal equation-(5.17) source-tail term,
and finally for the identity placement of the canonical normalized actual-
error anchor.  The first theorem derives the `O1` estimate from the supported
paper-root majorant boundary; the other two keep the exact operator estimate
explicit.

The hypotheses are deliberately full-product hypotheses on the displayed
configuration carrier.  Fixed-head tail integrability does not provide them,
and integrability of an already integrated signed marginal does not control
the integral of the pointwise norm.  This module constructs neither source
measurability nor majorant integrability, does not infer realized paper-root
support or a full complementary flow, and performs no sum over tail counts,
classes, subsets, or placements.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- At the Definition-5.10 paper-root boundary, the exact `O1` premise is
already automatic.  Thus only measurability of the literal source pullback
and full-product integrability of the supported majorant pullback remain. -/
theorem paperRootSupportedActualError_integrable_of_fullProductMajorant
    {d s N : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (boundary : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (density : Definition57Function (Definition51FullConfiguration d N))
    (sourceMeasurable : AEStronglyMeasurable
      (fun configuration : Boltzmann.Configuration d N =>
        source.physicalRetainedActualErrorOperator retained.1 density
          ((definition51FullConfigurationEquiv d N).symm configuration)) volume)
    (majorantIntegrable : Integrable
      (fun configuration : Boltzmann.Configuration d N =>
        boundary.supportedMajorant (fun full => |density full|)
          ((definition51FullConfigurationEquiv d N).symm configuration)) volume) :
    Integrable
      (fun configuration : Boltzmann.Configuration d N =>
        source.physicalRetainedActualErrorOperator retained.1 density
          ((definition51FullConfigurationEquiv d N).symm configuration)) volume := by
  apply majorantIntegrable.mono' sourceMeasurable
  filter_upwards with configuration
  simpa only [Real.norm_eq_abs] using
    boundary.physicalRetainedActualErrorOperator_O1_supportedMajorant density
      ((definition51FullConfigurationEquiv d N).symm configuration)

/-- A genuine full-product majorant, the exact Definition-1.6(7) operator
domination, and measurability of the literal source term imply full-tail
integrability.  This uses neither fixed-head slices nor an integrated signed
marginal. -/
theorem actualErrorSourceTailTerm_integrable_of_fullProductMajorant
    {d s n : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    (z : Boltzmann.Configuration d s)
    (indexed : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i))
    (majorant : Definition57LinearOperator
      (Definition51FullConfiguration d (s + n)))
    (operatorO1 : Definition16OperatorO1
      ((sources (s + n) (by omega)).physicalRetainedActualErrorOperator
        indexed.2.2.1.1)
      majorant)
    (sourceMeasurable : AEStronglyMeasurable
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed) volume)
    (majorantIntegrable : Integrable
      (fun tail : Boltzmann.Configuration d n =>
        majorant
          (fun full =>
            |definition536PreviousSignedSectorDensity data i (s + n) full|)
          ((definition51FullConfigurationEquiv d (s + n)).symm
            (Boltzmann.Statistical.appendConfiguration z tail))) volume) :
    Integrable
      (definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n indexed) volume := by
  apply majorantIntegrable.mono' sourceMeasurable
  filter_upwards with tail
  simpa only [definition537PhysicalActualErrorEquation517SourceTailTerm,
    Real.norm_eq_abs] using
    operatorO1
      (definition536PreviousSignedSectorDensity data i (s + n))
      ((definition51FullConfigurationEquiv d (s + n)).symm
        (Boltzmann.Statistical.appendConfiguration z tail))

/-- Identity-canonical specialization of the same honest full-product
majorant reduction. -/
theorem identityCanonicalFullTail_integrable_of_fullProductMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (majorant : Definition57LinearOperator
      (Definition51FullConfiguration d
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k))))
    (operatorO1 : Definition16OperatorO1
      ((sources
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) (by omega))
        |>.physicalRetainedActualErrorOperator
          ((definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber
              (1 : NonrootLinePermutation
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).representative.1)).1.1)
      majorant)
    (sourceMeasurable : AEStronglyMeasurable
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
          fullTail) volume)
    (majorantIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) =>
        majorant
          (fun full =>
            |definition536PreviousSignedSectorDensity data i
              (s + (definition537Definition511FErrorParticleCount
                definition511Class - s + k)) full|)
          ((definition51FullConfigurationEquiv d
            (s + (definition537Definition511FErrorParticleCount
              definition511Class - s + k))).symm
            (Boltzmann.Statistical.appendConfiguration
              (paperConfigurationToConfiguration z) fullTail))) volume) :
    Integrable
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
          fullTail) volume := by
  exact actualErrorSourceTailTerm_integrable_of_fullProductMajorant
    (paperConfigurationToConfiguration z)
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
    majorant operatorO1 sourceMeasurable majorantIntegrable

end

end Boltzmann.HardSphere
