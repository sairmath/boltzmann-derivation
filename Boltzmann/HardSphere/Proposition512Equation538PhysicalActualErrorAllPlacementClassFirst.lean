module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFullTailNormalizationTransport
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst

/-!
# All-placement actual-error class-first constructor

This module lifts the canonical full-tail joint-`L1` endpoint through an
explicitly supplied normalization residual for every honest actual-error
placement.  Each residual chooses its own canonical-anchor permutation; the
corresponding canonical joint measurability and nonnegative norm-marginal
integrability hypotheses remain explicit.

At arbitrary ambient tail count `n`, an honest admissible subset proves
`|M|ₚ-s ≤ n`; the exact shift is then `k = n-(|M|ₚ-s)`.  Dependent
substitution transports the subset, placement, configuration carrier, and
literal source term together to `n = (|M|ₚ-s)+k`.  No arbitrary cardinality
equivalence is selected.  The honest placement itself supplies physical
support, so termwise integrability needs no unsupported branch.  The existing
support-conditional bridge separately eliminates unsupported placement
fibers by `IsEmpty`.

The finite-carrier `of_termIntegrable` constructor derives fixed-`n`
countability and integrated-norm summability.  Its nonempty placement-fiber
case uses the exact `permutationToFiber_surjective` map, while its empty case
is immediate.  Support-conditional subset covariance and the genuinely
infinite shifted product-norm summability remain explicit inputs.

This module does not construct a normalization residual, prove operator or
density covariance, convert an aggregate identity into a termwise identity,
use signed cancellation, or prove the required summability over infinitely
many `k`.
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

/-- Construct the complete actual-error class-first boundary from canonical
joint-`L1` data and exact full-tail normalization residuals for every honest
placement. -/
theorem of_paperRoot_canonicalJointL1_fullTailNormalization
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
    (covariance : ∀ n,
      Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
        data i family sources (paperConfigurationToConfiguration z) n)
    (shiftedProductNormSummable : Summable fun indexed :
        Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
      ‖definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources (paperConfigurationToConfiguration z)
          indexed.1 indexed.2‖) :
    Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z) := by
  apply of_termIntegrable ?_ covariance shiftedProductNormSummable
  intro n indexed
  rcases indexed with ⟨definition511Class, subset, placement⟩
  let nonrootCount :=
    definition537Definition511FErrorParticleCount definition511Class - s
  have nonroot_le : nonrootCount ≤ n := by
    exact definition537_errorDefinition511_nonroot_le_ambientTail subset
  generalize k_eq : n - nonrootCount = k
  have tailCount_eq : n = nonrootCount + k := by
    omega
  subst n
  let support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class :=
    definition538PhysicalActualErrorPlacement_implies_classSupport placement
  let residual := normalizationResidual definition511Class support k
    subset placement
  exact
    Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1
      assembly z definition511Class support k subset placement residual
        (canonicalJointMeasurable definition511Class support k
          residual.canonicalPermutation)
        (canonicalNormMarginalIntegrable definition511Class support k
          residual.canonicalPermutation)

end Definition538PhysicalPaperRootActualErrorClassFirstBoundary

end

end Boltzmann.HardSphere
