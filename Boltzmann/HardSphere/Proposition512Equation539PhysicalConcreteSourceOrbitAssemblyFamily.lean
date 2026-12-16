module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorCanonicalBridgeDownstream
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalConcreteSourceOrbitFiniteSummabilityProvenance

/-!
# Uniform concrete source-orbit assembly from source-coherent reindexing

The canonical actual-error Fubini chain constructs the source-tail marginal
bridge for every Definition-5.11 error class, physical-support witness, and
shifted tail count from the integrated normalized-tail reindexing boundary at
one paper root.  Applying that construction uniformly in the root and then
using finite regular and error class orbits produces the complete concrete
source assembly required by the Proposition-5.12 recurrence.

The regular fixed-class source-orbit bridges remain explicit.  This module
does not construct their Penrose blocks, strict factorizations, physical
placement bridges, post-`L1` covariance, or integral--series interchange
data.  It also does not construct the common reindexing family or the supplied
physical actual-error Tonelli assembly.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Construct the concrete regular-plus-actual source assembly at every paper
root from a uniform integrated reindexing family and the still-explicit
regular fixed-class source-orbit bridges.

For the actual branch, the source-coherent Fubini theorem derives every
source-tail marginal bridge from the same rootwise reindexing boundary and
the sector family selected by `actualAssembly`.  Finiteness of the regular
and error Definition-5.11 quotients supplies both flattened-orbit summability
fields. -/
noncomputable def
    definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses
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
    (reindexing : ∀ z : PaperConfiguration d s,
      Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (regularClassBridge : ∀ (z : PaperConfiguration d s)
      (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s),
      Definition539PhysicalRegularSourceOrbitBridgeBoundary data realBoundary i
        family sources z penrose definition511Class) :
    ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          penrose unsignedBlocks realizations actualAssembly z :=
  fun z ↦
    Definition539PhysicalConcreteSourceOrbitAssemblyBoundary.of_finiteClasses
      (reindexing z) (regularClassBridge z)
      (definition538PhysicalActualErrorSourceTailMarginalBridgeFamily_of_sourceCoherentReindexing
        sources unsignedBlocks
          (definition536Equation517PhysicalActualErrorSectorBoundaryFamilyOfMajorants
            actualAssembly.physicalErrorMajorants)
        z (reindexing z))

end

end Boltzmann.HardSphere
