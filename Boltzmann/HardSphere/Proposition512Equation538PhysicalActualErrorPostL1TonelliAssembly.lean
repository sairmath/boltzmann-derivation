module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPostL1Assembly
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPhysicalMajorantTonelliBridge

/-!
# Support-injectivity-free physical post-`L1` assembly

This file assembles the strict physical equation-(5.17) chain into the
post-`L1` boundary used after equation (5.38), using the multi-preimage
Tonelli bridge.  The underlying source and sector construction is exactly the
strict quotient-fiber construction of
`Proposition512Equation538PhysicalActualErrorPostL1Assembly`: finite
equation-(5.6) data and termwise Definition-1.6(7) estimates derive the
aggregate `O1` estimate and the canonical retained actual-error operator.

The cross-carrier field is now
`Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary`.  Its sole
premise is the retained-coordinate lift identity for the equation-(5.17)
unsigned block.  The fixed-tail equation-(5.17)--equation-(5.32) identity is
derived by nonnegative Tonelli interchange, with no global support-injectivity
assumption on the prescribed flow.  Equation (5.35) then supplies the complete
physical-majorant `HasSum` exactly as in the existing constructor.

The only remaining analytic fields are the normalized realization chart,
fixed-tail integrability, and the non-root integral--series interchange.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Strict physical Tonelli assembly -/

/-- The data needed to assemble the genuine physical equation-(5.25)/(5.26)
source through the strict quotient-fiber equation-(5.6) majorant and the
support-injectivity-free fixed-tail Tonelli bridge.

The `physicalErrorMajorants` field contains the finite physical discarded-
complement enumeration, exact equation-(5.6) identity, and termwise `O1`
estimates.  Consequently, the local aggregate `O1` estimate is derived rather
than stored.  The `bridge` field contains only the retained-lift identity; it
stores neither support injectivity nor the fixed-tail equality that Tonelli
derives from that identity. -/
structure Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Type where
  physicalErrorMajorants :
    Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
      sources unsignedBlocks
  bridge :
    Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
      data i family
        (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks physicalErrorMajorants)
        realizations
  realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
    (realizations M).flow.dynamics.labels =
      remark513PhysicalNormalizedLineLabeling M.1 support.1
  tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
    Definition538Equation517ActualErrorTailIntegralBoundary
      (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
        sources unsignedBlocks physicalErrorMajorants M support k)
  nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks physicalErrorMajorants)
        M support root)

namespace Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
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

/-- Derive the fine-grained post-`L1` constructor from the genuine physical
source, strict quotient-fiber majorants, and the support-injectivity-free
Tonelli bridge.  The aggregate `O1` estimate, fixed-tail identity, and
equation-(5.35) majorant `HasSum` are all derived results. -/
theorem toActualErrorPostL1ConstructorBoundary
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family
        (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks boundary.physicalErrorMajorants)
        realizations := by
  exact boundary.bridge.toActualErrorPostL1ConstructorBoundary
    compatibility realBoundary boundary.realization_chart
      boundary.tail_integrable boundary.nonroot_integral_tsum

/-- Assemble the physical equation-(5.25)/(5.26), equation-(5.6),
equation-(5.17), equation-(5.35), and multi-preimage fixed-tail Tonelli chain
into the exact post-`L1` boundary consumed by the equation-(5.38)
actual-error series. -/
theorem toActualErrorPostL1Boundary
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1Boundary data decomposition
      analytic i family
        (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks boundary.physicalErrorMajorants)
        realizations := by
  exact
    (boundary.toActualErrorPostL1ConstructorBoundary
      compatibility realBoundary).toActualErrorPostL1Boundary
        compatibility realBoundary

end Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary

end

end Boltzmann.HardSphere
