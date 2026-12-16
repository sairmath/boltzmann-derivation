module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootFiniteSummabilityProvenance

/-!
# Paper-root actual source provenance from class-first integration

The paper-root class-first boundary already supplies integrability of every
literal retained actual-error source term.  Reusing the paper-root post-`L1`
assembly's realized support, supported majorants, and full-flow bridges makes
the corresponding source-built sector family definitionally identical to the
paper-root sector family.  The established source-coherent Fubini theorem
therefore constructs every source-tail-marginal bridge without another
reindexing or integrability premise.

Together with finiteness of the complete dependent error orbit, this leaves
only the class-first equation-(5.38) boundary as an explicit input to the
actual ambient bridge.  The supplied assembly, its `FullFlow` data, all
majorants, chart and post-`L1` integrability, and every support dependency are
preserved unchanged.  No placement-coverage assertion is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-- Repackage the paper-root assembly's local physical data as the existing
source-coherent sector boundary family. -/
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

/-- Class-first source integrability and the source-coherent Fubini theorem
construct one exact paper-root source-tail-marginal bridge. -/
private noncomputable def paperRootSourceTailMarginal_of_classFirst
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
    (classFirst : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)
    (k : ℕ) :
    Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks assembly.realizedSupport
            assembly.paperRootMajorants assembly.fullFlow)
      z definition511Class support k := by
  let boundaries := paperRootSectorBoundaries assembly
  refine
    { anchor := definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k
      faithful := anchor_faithful
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k)
      permutationTransport :=
        definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k
      source_integral_eq_actualTailMarginal_integral := ?_ }
  intro permutation
  simpa [boundaries, paperRootSectorBoundaries,
      definition536Equation517PhysicalActualErrorPaperRootSectorFamily,
      definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource]
    using
      definition538PhysicalActualErrorPlacement_sourceIntegral_eq_sourceCoherentSectorMarginal
        sources unsignedBlocks boundaries z definition511Class support k
          permutation
          ((classFirst.integration
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)).term_integrable
            ⟨definition511Class,
              definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                (definition537Definition511FErrorParticleCount
                  definition511Class - s + k)
                definition511Class (by omega),
              (definition538PhysicalActualErrorNormalizedAnchor
                definition511Class support k).permutationToFiber permutation⟩)

/-- Construct the paper-root actual ambient bridge from its class-first
equation-(5.38) boundary.  The source-tail-marginal family is derived from
that boundary's fixed-tail integrability, while flattened orbit summability
is derived from finite error classes. -/
noncomputable def
    definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_classFirst_finiteOrbit
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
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
    {assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z)) :
    Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z :=
  definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit
    classFirst
    (fun definition511Class support k ↦
      paperRootSourceTailMarginal_of_classFirst assembly z classFirst
        definition511Class support k)

end

end Boltzmann.HardSphere
