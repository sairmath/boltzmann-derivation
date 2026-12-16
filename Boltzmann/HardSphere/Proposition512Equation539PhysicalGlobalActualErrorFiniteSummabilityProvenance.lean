module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalActualErrorSourceOrbitBridge
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Finite-summability provenance for the generic actual source-orbit bridge

The exact Definition-5.11 error quotient is finite, and every normalized
nonroot-permutation fiber is finite.  Therefore the complete dependent
Remark-5.13 actual-error orbit is summable directly by finiteness.

The constructor below retains the global normalized-tail reindexing boundary
and the source-tail-marginal bridge for every error class, physical support,
and tail count.  It reuses the common reindexing boundary in each fixed-class
source-orbit bridge and fills only the formerly explicit flattened-orbit
summability field.  It does not construct the supplied post-`L1` assembly,
placement anchors, faithfulness, permutation transports, integral
equalities, or source reindexing data.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Construct the generic global actual-error source-orbit bridge from its
exact physical source provenance, with flattened-orbit summability supplied
by finiteness of the dependent error-orbit index. -/
noncomputable def
    definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit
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
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition512Equation533PhysicalActualErrorSectorFamily assembly)
          z definition511Class support k) :
    Definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z where
  reindexing := reindexing
  classBridge definition511Class :=
    { reindexing := reindexing
      placementBridge := fun support k ↦
        sourceTailMarginal definition511Class support k }
  orbit_summable := by
    letI : Finite
        (Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s) :=
      definition511FError_finite
    exact Summable.of_finite

end

end Boltzmann.HardSphere
