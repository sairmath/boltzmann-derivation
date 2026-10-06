module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPermutationTransportProvenance

/-!
# Physical source-tail marginal residual after proving faithfulness

The canonical normalized placement anchor is faithful by the exact-error
rigidity theorem.  The physically aligned permutation transport is already
constructed by the permutation-transport provenance layer.  Consequently,
the exact dependent full-tail-to-iterated-tail integral equality is the sole
remaining input to the aligned source-tail marginal residual.

The public smart constructor below preserves the exact transport, source,
sector, root configuration, Definition-5.11 class, support, and shifted-tail
dependencies.  Private witnesses verify that the resulting residual feeds
the existing canonical-residual and original bridge-boundary constructors
without any further premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace
  Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {definition511Class : Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {support : Definition511FErrorPhysicalSupport
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    definition511Class}
  {k : ℕ}

/-- Once the physical permutation transport has been constructed, the exact
dependent integral equality is the only remaining input to the aligned
source-tail marginal residual. -/
noncomputable def of_sourceIntegralEq
    (source_integral_eq_actualTailMarginal_integral :
      ∀ permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1,
      let orbitPermutation :=
        definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation
      let representative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩
      let representativeSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class support orbitPermutation
      (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber permutation⟩
          tail ∂volume) =
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          definition538Equation517ActualErrorTailMarginal
            (sectors representative representativeSupport k)
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling representative.1
                representativeSupport.1)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation,
                nonroot)) ∂volume) :
    Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary
      data i family sources sectors z definition511Class support k where
  faithful := anchor_faithful
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k)
  source_integral_eq_actualTailMarginal_integral :=
    source_integral_eq_actualTailMarginal_integral

/-- The sole integral-equality input also fills the canonical residual. -/
private noncomputable def canonicalResidualBoundary_of_sourceIntegralEq
    (source_integral_eq_actualTailMarginal_integral :
      ∀ permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1,
      let orbitPermutation :=
        definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation
      let representative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩
      let representativeSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class support orbitPermutation
      (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber permutation⟩
          tail ∂volume) =
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          definition538Equation517ActualErrorTailMarginal
            (sectors representative representativeSupport k)
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling representative.1
                representativeSupport.1)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation,
                nonroot)) ∂volume) :
    Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary
      data i family sources sectors z definition511Class support k :=
  (of_sourceIntegralEq
    source_integral_eq_actualTailMarginal_integral).toCanonicalResidualBoundary

/-- The sole integral-equality input also fills the original bridge boundary. -/
private noncomputable def sourceTailMarginalBridgeBoundary_of_sourceIntegralEq
    (source_integral_eq_actualTailMarginal_integral :
      ∀ permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1,
      let orbitPermutation :=
        definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation
      let representative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩
      let representativeSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class support orbitPermutation
      (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber permutation⟩
          tail ∂volume) =
        ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
          definition538Equation517ActualErrorTailMarginal
            (sectors representative representativeSupport k)
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling representative.1
                representativeSupport.1)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation,
                nonroot)) ∂volume) :
    Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources sectors z definition511Class support k :=
  (canonicalResidualBoundary_of_sourceIntegralEq
    source_integral_eq_actualTailMarginal_integral).toBoundary

end
  Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary

end

end Boltzmann.HardSphere
