module

public import Boltzmann.HardSphere.Proposition512Equation48PositiveSignedCompatibilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootStrictFiniteSummabilityClosure

/-!
# Automatic positive/signed compatibility for the strict equation-(5.39) closure

The exact Definition-4.8 grand-canonical dynamics generate their complete
positive/signed compatibility family.  This module specializes the minimal
strict finite-upper-class paper-root closure to that canonical family, so no
separate compatibility witness remains.  The two strict source bridges and
the upper integrability family are unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The two strict source bridges and upper integrability construct the exact
equation-(5.39) global identity closure without a separately supplied
positive/signed compatibility witness. -/
theorem definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass_of_data
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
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
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    {z : PaperConfiguration d s}
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualBridge :
      Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
        decomposition analytic
          (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
          realBoundary i family sources unsignedBlocks realizations assembly z)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition539PhysicalPaperRootGlobalIdentityClosureBoundary data
      decomposition analytic
        (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
        realBoundary i family sources unsignedBlocks realizations assembly
          penrose upperIntegrableFamily z regularBridge.classFirst :=
  definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass
    regularBridge actualBridge upperIntegrableFamily

end

end Boltzmann.HardSphere
