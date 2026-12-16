module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini

/-!
# Paper-root physical actual-error tail-slice integrability

For one supported Definition-5.11 actual-error class, one normalized-anchor
permutation, and one fixed nonroot head, this module transfers the discarded
tail integrability supplied by the paper-root post-`L1` Tonelli assembly to
the literal equation-(5.17) physical source-tail term.  The transfer uses the
exact source-coherent integrand equality, so the source carrier, normalized
admissible subset, honest placement, and dependent ambient cast are retained.

This is a fixed-head slice theorem.  It does not assert joint integrability
on the full nonroot-times-discarded tail: that requires Tonelli control of
the integral of the norm, which is not supplied by an integrable signed
marginal.  It also does not transport integrability to an arbitrary
admissible subset and placement: that requires termwise physical covariance
under the root-fixed normalization permutation.  No placement constancy,
coverage, cardinality surrogate, or new full-flow premise is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem actualErrorOrbit_particleCount_eq_lineCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition537Definition511FErrorParticleCount definition511Class =
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  calc
    definition537Definition511FErrorParticleCount definition511Class =
        definition537Definition511FErrorParticleCount
          (definition511FErrorClass
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) := congrArg
              definition537Definition511FErrorParticleCount
              (definition511FErrorClass_actualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).symm
    _ = representative.1.data.incidence.lineCount := by
      rw [definition537Definition511FErrorParticleCount_mk,
        representative.1.data.incidence.particleLineNumber_eq_lineCount]

private theorem paperRootSectorBoundaries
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
        data i family sources unsignedBlocks realizations) :
    Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
      sources unsignedBlocks :=
  fun M support k ↦
    definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary
      (assembly.realizedSupport M support k)
      (assembly.paperRootMajorants M support k
        (assembly.realizedSupport M support k))
      (assembly.fullFlow M support k)

/-- Every fixed-head discarded-tail slice of a canonical normalized physical
actual-error placement is integrable under the exact paper-root assembly. -/
theorem
    definition538PhysicalActualErrorCanonicalPlacement_tailSlice_integrable_of_paperRoot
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
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1)
    (head : Boltzmann.Configuration d
      ((definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class,
          definition538PhysicalActualErrorNormalizedPermutationTransport
            definition511Class support k permutation⟩).1.data.incidence.lineCount - s)) :
    let orbitPermutation :=
      definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation
    let count_eq :=
      actualErrorOrbit_particleCount_eq_lineCount
        definition511Class orbitPermutation
    let tailCount_eq := congrArg
      (fun particleCount : ℕ ↦ particleCount - s + k) count_eq
    Integrable
      (fun tail : Boltzmann.Configuration d k ↦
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
          (tailCount_eq.symm ▸
            Boltzmann.Statistical.appendConfiguration head tail)) volume := by
  dsimp only
  let orbitPermutation :=
    definition538PhysicalActualErrorNormalizedPermutationTransport
      definition511Class support k permutation
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support orbitPermutation
  let boundaries := paperRootSectorBoundaries assembly
  let sector :=
    definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
      sources unsignedBlocks boundaries representative representativeSupport k
  let retainedConfiguration :=
    definition538PhysicalNormalizedFixedRootHeadAssembly
      representative.1 representativeSupport.1
      (definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
      z head
  have sectorIntegrable :=
    (assembly.tail_integrable representative representativeSupport k)
      |>.actual_integrable retainedConfiguration
  apply sectorIntegrable.congr
  filter_upwards with tail
  have source_eq_sector :=
    definition538PhysicalActualErrorPlacement_sourceIntegrand_eq_sourceCoherentSectorTailIntegrand
      sources unsignedBlocks boundaries z definition511Class support k
        permutation head tail
  simpa [sector, boundaries, paperRootSectorBoundaries,
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily,
    definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource,
    Definition536Equation517PhysicalActualErrorSectorBoundary.toActualErrorSector,
    definition536Equation517PhysicalActualErrorPaperRoot_toSectorBoundary,
    definition538Equation517ActualErrorTailIntegrand,
    definition517ActualErrorTailIntegrand]
    using source_eq_sector.symm

end

end Boltzmann.HardSphere
