module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorSector
public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorMajorant
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPhysicalMajorantBridge

/-!
# Strict physical assembly of the equation-(5.38) actual-error boundary

This file assembles the strict physical equation-(5.17) chain into the
post-`L1` boundary used after equation (5.38).  At every normalized no-link
exact-error molecule and tail count, the input is the genuine quotient-fiber
majorant boundary: a finite equation-(5.6) expansion and termwise
Definition-1.6(7) estimates for the physical equation-(5.25)/(5.26) source.
The aggregate `O1` estimate is derived by the strict physical majorant theorem
and is therefore not an assembly premise.

The resulting sectors are canonical: their actual operators are the retained
operators of the supplied ambient sources, and their unsigned blocks are the
supplied full-carrier blocks.  The physical fixed-tail bridge then derives the
equation-(5.17)--equation-(5.32) equality.  Finally equation (5.35) turns that
equality into the complete physical-majorant `HasSum`.  Thus neither the
aggregate `O1` estimate nor the fixed-tail equality nor the majorant-series
identity is assumed here.

The remaining assembly fields are exactly the strict physical finite
equation-(5.6)/termwise data, the support-injectivity and retained-lift bridge,
the normalized realization chart, fixed-tail integrability, and the non-root
integral--series interchange.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Pointwise strict physical majorants -/

/-- Genuine quotient-fiber equation-(5.6) and termwise `O1` data for every
source-coherent normalized no-link actual-error sector and every tail count.

Each value contains a finite enumeration of the physical discarded-
complement fiber, the descended complementary-flow summability certificate,
the discarded blocks, the exact finite equation-(5.6) operator identity, and
the termwise Definition-1.6(7) estimates. -/
def Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i) : Type :=
  ∀ (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ),
    Definition510Equation517PhysicalErrorMajorantBoundary
      (family.truncated (M.1.data.incidence.lineCount + k))
      parameters.tau
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalErrorPairOperators
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalErrorPairOperators_pointwiseSummable
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k)
      (unsignedBlocks M support k)

/-- Derive the local source-coherent sector boundary from finite physical
equation-(5.6) and termwise `O1` data.  In particular, the aggregate
Definition-1.6(7) estimate in the target is a theorem. -/
theorem definition536Equation517PhysicalActualErrorSectorBoundaryFamilyOfMajorants
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    (majorants :
      Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
        sources unsignedBlocks) :
    Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
      sources unsignedBlocks :=
  fun M support k ↦
    (majorants M support k).toDefinition536PhysicalActualErrorSectorBoundary

/-- The canonical local actual-error sector family obtained from the ambient
equation-(5.25)/(5.26) sources and strict physical finite majorants. -/
def definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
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
    (majorants :
      Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
        sources unsignedBlocks) :
    Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
  definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
    sources unsignedBlocks
      (definition536Equation517PhysicalActualErrorSectorBoundaryFamilyOfMajorants
        majorants)

/-- The actual operator in the canonical sector family is definitionally the
genuine quotient-fiber retained operator of the ambient physical source. -/
@[simp]
theorem
    definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants_actualErrorOperator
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
    (majorants :
      Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
        sources unsignedBlocks majorants M support k).actualErrorOperator =
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k) :=
  rfl

/-! ## Strict physical post-L1 assembly -/

/-- The remaining data needed to assemble the strict physical source chain
into the post-`L1` actual-error boundary.

The `physicalErrorMajorants` field is the underlying finite physical
equation-(5.6)/termwise input.  It constructs the sector family appearing in
all later fields.  The `bridge` field contains exactly support injectivity of
the equation-(5.32) realization and the retained-coordinate lift identity for
the equation-(5.17) unsigned block.  No aggregate `O1`, fixed-tail equality,
or physical-majorant `HasSum` is stored. -/
structure Definition538Equation517PhysicalActualErrorPostL1AssemblyBoundary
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
    Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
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

namespace Definition538Equation517PhysicalActualErrorPostL1AssemblyBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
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

/-- The strict physical bridge derives the fine-grained constructor boundary.
Its fixed-tail equation-(5.17)--equation-(5.32) field is therefore a theorem,
not an additional assembly premise. -/
theorem toActualErrorPostL1ConstructorBoundary
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPostL1AssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family
        (definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks boundary.physicalErrorMajorants)
        realizations := by
  exact boundary.bridge.toActualErrorPostL1ConstructorBoundary
    compatibility realBoundary boundary.realization_chart
      boundary.tail_integrable boundary.nonroot_integral_tsum

/-- Assemble the strict physical equation-(5.25)/(5.26), equation-(5.6),
equation-(5.17), equation-(5.35), and fixed-tail bridge chain into the exact
post-`L1` boundary consumed by the equation-(5.38) actual-error series.

The target aggregate `O1` estimate is derived from finite termwise physical
majorants.  Its fixed-tail equality is derived by the physical bridge, and
its majorant-series `HasSum` is derived from equation (5.35). -/
theorem toActualErrorPostL1Boundary
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (boundary :
      Definition538Equation517PhysicalActualErrorPostL1AssemblyBoundary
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

end Definition538Equation517PhysicalActualErrorPostL1AssemblyBoundary

end

end Boltzmann.HardSphere
