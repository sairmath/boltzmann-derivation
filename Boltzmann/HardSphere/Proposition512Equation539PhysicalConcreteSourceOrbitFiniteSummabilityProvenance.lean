module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalConcreteSourceOrbitAssembly
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalGlobalActualErrorFiniteSummabilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularFiniteSummabilityProvenance

/-!
# Concrete source-orbit assembly from finite class orbits

The committed regular and actual finite-orbit adapters remove both formerly
explicit flattened-orbit summability obligations.  This module combines them
at the concrete equation-(5.39) source boundary.

One common integrated normalized-tail reindexing boundary is used by both
branches.  The regular branch retains its fixed-class source-orbit bridges,
and the actual branch retains its source-tail-marginal bridge for every error
class, physical support, and tail count.  No summability premise is added or
stored separately by this constructor.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition539PhysicalConcreteSourceOrbitAssemblyBoundary

/-- Assemble the concrete regular-plus-actual source boundary from one common
reindexing boundary and the two exact classwise physical provenance families.
Both dependent orbit summability fields are supplied by finite classes. -/
noncomputable def of_finiteClasses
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
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {actualAssembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (regularClassBridge : ∀ definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
      Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
        family sources z penrose definition511Class)
    (sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition512Equation533PhysicalActualErrorSectorFamily
            actualAssembly)
          z definition511Class support k) :
    Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
      decomposition analytic compatibility realBoundary i family sources
        penrose unsignedBlocks realizations actualAssembly z where
  reindexing := reindexing
  regular :=
    Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary.of_finiteClasses
      reindexing regularClassBridge
  actual :=
    definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit
      reindexing sourceTailMarginal

end Definition539PhysicalConcreteSourceOrbitAssemblyBoundary

end

end Boltzmann.HardSphere
