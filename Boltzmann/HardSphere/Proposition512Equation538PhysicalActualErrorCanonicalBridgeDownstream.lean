module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorSourceOrbitBridge

/-!
# Canonical physical actual-error bridge consumers after equation (5.38)

The source-coherent Fubini constructor supplies a source-tail marginal bridge
for every Definition-5.11 actual-error class, every physical-support witness,
and every shifted tail count from the single existing integrated reindexing
boundary.  The first endpoint below exposes that dependent family; the
second applies the existing finite-placement theorem and identifies one
fixed-`k` source term with its complete physical permutation orbit of actual
tail marginals.

For the next fixed-class consumer, a strict physical post-`L1` Tonelli
assembly selects the same source-built sector family.  Its stored physical
majorants, retained-lift bridge, chart, tail integrability, and nonroot
integral-series data combine with reindexing to construct the existing
source-orbit bridge and its complete shifted-`k` series endpoint.

This module does not construct the Tonelli assembly, its physical
majorants, any paper-root realized-support or `FullFlow` data, or global
summability of the dependent orbit over all error classes.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Every class, support witness, and shifted tail count -/

/-- One integrated reindexing boundary supplies the canonical physical
source-tail bridge for every Definition-5.11 actual-error class, every
physical-support witness, and every shifted tail count. -/
noncomputable def
    definition538PhysicalActualErrorSourceTailMarginalBridgeFamily_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z)) :
    ∀ (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
            sources unsignedBlocks boundaries)
          z definition511Class support k :=
  fun definition511Class support k ↦
    definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary_of_sourceCoherentReindexing
      sources unsignedBlocks boundaries z reindexing definition511Class
        support k

/-- The resulting first downstream endpoint: the normalized fixed-`k`
source placement sum is the complete finite physical permutation orbit of
actual factorial tail marginals. -/
theorem
    definition538PhysicalActualErrorShiftedSourceTerm_eq_actualTailMarginalOrbit_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources (paperConfigurationToConfiguration z)
          definition511Class k =
      ∑ orbitPermutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount
              definition511Class - s) *
          ∫ nonroot : MoleculeNonrootConfiguration d
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
                sources unsignedBlocks boundaries)
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩)
              (definition538PhysicalActualErrorOrbitRepresentativeSupport
                definition511Class support orbitPermutation)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation)
              k nonroot ∂volume :=
  (definition538PhysicalActualErrorSourceTailMarginalBridgeFamily_of_sourceCoherentReindexing
    sources unsignedBlocks boundaries z reindexing definition511Class support
      k).shiftedSourceTerm_eq_actualTailMarginalOrbit

/-! ## One complete class-level actual tail-marginal series -/

/-- The strict physical Tonelli assembly provides the canonical source-built
sector family and its majorant/tail data.  Together with reindexing it fills
the complete fixed-class source-orbit bridge. -/
noncomputable def
    definition539PhysicalActualErrorSourceOrbitBridgeBoundary_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Definition539PhysicalActualErrorSourceOrbitBridgeBoundary
      data decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z definition511Class where
  reindexing := reindexing
  placementBridge support k :=
    definition538PhysicalActualErrorSourceTailMarginalBridgeFamily_of_sourceCoherentReindexing
      sources unsignedBlocks
        (definition536Equation517PhysicalActualErrorSectorBoundaryFamilyOfMajorants
          assembly.physicalErrorMajorants)
      z reindexing definition511Class support k

/-- The complete shifted source series for one actual-error class is the
finite source-derived physical orbit fiber.  The infinite `k`-series and its
actual tail marginals are those already certified by the Tonelli assembly. -/
theorem
    definition539PhysicalActualErrorShiftedSourceSeries_eq_physicalActualErrorOrbitFiber_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k =
      ∑ permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z ⟨definition511Class, permutation⟩ :=
  (definition539PhysicalActualErrorSourceOrbitBridgeBoundary_of_sourceCoherentReindexing
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly z reindexing definition511Class)
    |>.shiftedSourceSeries_eq_physicalActualErrorOrbitFiber

end

end Boltzmann.HardSphere
