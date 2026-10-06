module

public import Boltzmann.HardSphere.Proposition512Equation48PositiveSignedCompatibilityProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly

/-!
# Automatic positive/signed paper-root post-L1 projections

The concrete Definition-4.8 data generate positive/signed compatibility.
This module uses that provenance to remove only the explicit compatibility
argument from the preferred support-aware Tonelli assembly's fine and coarse
post-`L1` projections.

The decomposition, analytic, real-correlation, assembly, physical sector
family, realizations, and conclusions remain literal.  This module does not
construct any of those inputs or alter the paper-root support, majorant, or
full-flow data stored in the assembly.
-/

@[expose] public section

namespace Boltzmann.HardSphere

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-- The preferred paper-root Tonelli assembly yields the fine post-`L1`
constructor without a separate positive/signed compatibility argument. -/
theorem toActualErrorPostL1ConstructorBoundary_automaticPositiveSigned
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks boundary.realizedSupport
            boundary.paperRootMajorants boundary.fullFlow)
        realizations := by
  exact boundary.toActualErrorPostL1ConstructorBoundary
    (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
    realBoundary

/-- The same automatic compatibility provenance reaches the coarse
equation-(5.38) actual-error post-`L1` boundary. -/
theorem toActualErrorPostL1Boundary_automaticPositiveSigned
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1Boundary
      data decomposition analytic i family
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks boundary.realizedSupport
            boundary.paperRootMajorants boundary.fullFlow)
        realizations := by
  exact boundary.toActualErrorPostL1Boundary decomposition analytic
    (definition48GrandCanonicalPositiveSignedCompatibility_of_data data)
    realBoundary

end Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary

end

end Boltzmann.HardSphere
