module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitProvenance
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Finite-summability provenance for the paper-root actual ambient bridge

The exact Definition-5.11 error quotient is finite, and every normalized
nonroot-permutation fiber is finite.  Hence the dependent Remark-5.13 index
of the paper-root actual-error orbit is finite, so its flattened target is
summable without a separate upper-series or domination premise.

The constructor below only discharges that summability field in the existing
actual ambient bridge.  It retains the class-first boundary and the exact
source-tail-marginal bridge for every class, physical support, and tail count.
It does not construct the supplied post-`L1` assembly, its full-flow data, or
any placement-coverage statement.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Construct the actual ambient bridge from its physical source provenance.

Finiteness of the exact dependent error-orbit index fills the former
flattened-target summability input internally. -/
noncomputable def
    definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit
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
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow)
          z definition511Class support k) :
    Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z :=
  definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges
    classFirst sourceTailMarginal (by
      letI : Finite
          (Definition511FError (parameters.definition57ParametersAt i)
            (i.1 + 1) s) := definition511FError_finite
      exact Summable.of_finite)

end

end Boltzmann.HardSphere
