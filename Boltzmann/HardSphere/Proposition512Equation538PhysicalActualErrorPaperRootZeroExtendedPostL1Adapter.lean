module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedNormalizedTail
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1Assembly
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly

/-!
# Zero-extended normalized-tail post-L1 adapters

This module supplies two separate thin adapters from the three-field
zero-extended normalized-tail boundary to the current equation-(5.38)
post-L1 assembly APIs.  The legacy adapter keeps the support-injective
physical bridge, while the preferred adapter keeps the Tonelli bridge.

Realized support and full complementary flow remain explicit inputs.  They
are used only to identify the zero-extended supported majorant with the
legacy sector majorant and are never inferred from normalization or absence
of links.  No positivity, orbit coverage, or final equation-(5.39) consumer
closure is asserted here.
-/

@[expose] public section
namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable instance moleculeNonrootVolume_sigmaFinite_local
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

namespace
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary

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
  {majorants :
    Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
      sources unsignedBlocks}

/-! ## Adapter to the existing equation-(5.38) and equation-(5.39) spine -/

/-- On explicitly realized support, the zero-extended supported majorant and
the legacy sector's full-flow majorant agree exactly when the separately
supplied equation-(5.6) bridge is present.

The statement mentions no zero-extended normalized-tail boundary; it lives in
this namespace only because it shares that section's variable block.  It is
public because the measurability route also needs to pass between the two
majorant presentations. -/
theorem zeroExtendedMajorant_eq_sectorPhysicalMajorant
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
        sources unsignedBlocks majorants M support k =
      (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks realizedSupport majorants fullFlow
        M support k).physicalMajorant := by
  classical
  let source := sources (M.1.data.incidence.lineCount + k)
    (definition536Equation517PhysicalActualError_rootCount_le_ambient M k)
  let supportAtSource := realizedSupport M support k
  let localMajorant := majorants M support k supportAtSource
  let localFullFlow := fullFlow M support k
  let sector :=
    definition536Equation517PhysicalActualErrorPaperRootSectorFamily
      sources unsignedBlocks realizedSupport majorants fullFlow M support k
  rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
    dite_eq_left supportAtSource]
  let retained :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      M support.1 support.2 k
  let isError : Definition57PhysicalExactIsFErrorRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s retained.1 :=
    ⟨M.2, support.2⟩
  have retainedClass_eq :
      (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
        M support k source supportAtSource).1 =
        definition510Equation517PhysicalErrorRetainedClassOfRepresentative
          retained isError := by
    rfl
  have flowMap_eq :
      definition510Equation517PhysicalErrorComplementFlowMap
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau =
        definition510Equation517ComplementFlowMap
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau := by
    rw [retainedClass_eq]
    simp [retained]
  have flowOperator_eq :
      definition510Equation517PhysicalErrorComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau
          localFullFlow.complementFlowSummable =
        definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable := by
    exact definition55FlowLinearOperator_eq_of_flow_eq flowMap_eq
      localFullFlow.complementFlowSummable sector.complementFlowSummable
  calc
    localMajorant.supportedMajorant =
        (unsignedBlocks M support k).comp
          localMajorant.supportedDiscardedBlockOperator := rfl
    _ = (unsignedBlocks M support k).comp
        (definition510Equation517PhysicalErrorComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
            M support k source supportAtSource).1 parameters.tau
          localFullFlow.complementFlowSummable) :=
      congrArg (fun operator ↦ (unsignedBlocks M support k).comp operator)
        localFullFlow.equation56.symm
    _ = (unsignedBlocks M support k).comp
        (definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable) :=
      congrArg (fun operator ↦ (unsignedBlocks M support k).comp operator)
        flowOperator_eq
    _ = sector.physicalMajorant := rfl

/-- The all-tail zero-extended integrability boundary specializes to the
legacy realized sector once realized support and full flow are supplied.
These structural families are not inferred from the normalized-tail data. -/
private theorem toSectorTailIntegralBoundary
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    Definition538Equation517ActualErrorTailIntegralBoundary
      (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks realizedSupport majorants fullFlow
        M support k) := by
  let zeroBoundary := boundary.tail_integrable M support k
  constructor
  · exact zeroBoundary.actual_integrable
  · rw [← zeroExtendedMajorant_eq_sectorPhysicalMajorant
      (sources := sources) (unsignedBlocks := unsignedBlocks)
      (majorants := majorants) realizedSupport fullFlow M support k]
    exact zeroBoundary.majorant_integrable

/-- Once the separately supplied realized-support and full-flow families make
the legacy sector type available, its actual normalized term is definitionally
the same unchanged source term used above.  The full flow is not used to prove
this equality. -/
private theorem actual_nonroot_term_eq_sectorFamily
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) :
    definition538Equation517ActualErrorFactorialTailNonrootTerm
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport majorants fullFlow)
        M support root k =
      definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k := by
  rfl

/-- Fill the exact non-root integral--series field consumed by the current
post-`L1` assembly and its equation-(5.39) descendants.  Realized support and
full flow remain explicit only because the current consumer is parameterized
by the legacy sector carrier. -/
private theorem toSectorNonrootIntegralTsumBoundary
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    Definition538IntegralTsumBoundary volume
      (definition538Equation517ActualErrorFactorialTailNonrootTerm
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport majorants fullFlow)
        M support root) := by
  have term_eq :
      definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport majorants fullFlow)
          M support root =
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources M support root := by
    funext k
    exact actual_nonroot_term_eq_sectorFamily
      (sources := sources) (unsignedBlocks := unsignedBlocks)
      (majorants := majorants) realizedSupport fullFlow M support root k
  rw [term_eq]
  exact boundary.toActualNonrootIntegralTsumBoundary M support root

/-- Legacy concrete assembly adapter.  It is kept separate from the preferred
Tonelli adapter, and therefore retains the older support-injective physical
bridge as an explicit premise. -/
def toPaperRootPostL1Assembly
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (bridge :
      Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport majorants fullFlow)
          realizations)
    (realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1) :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1AssemblyBoundary
      data i family sources unsignedBlocks realizations where
  realizedSupport := realizedSupport
  paperRootMajorants := majorants
  fullFlow := fullFlow
  bridge := bridge
  realization_chart := realization_chart
  tail_integrable :=
    boundary.toSectorTailIntegralBoundary realizedSupport fullFlow
  nonroot_integral_tsum :=
    boundary.toSectorNonrootIntegralTsumBoundary realizedSupport fullFlow

/-- Concrete assembly adapter: the zero-extended normalized-tail boundary
discharges `nonroot_integral_tsum` in the preferred Tonelli assembly.  Every
other structural or analytic premise remains visible. -/
def toPaperRootPostL1TonelliAssembly
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport majorants fullFlow)
          realizations)
    (realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1) :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations where
  realizedSupport := realizedSupport
  paperRootMajorants := majorants
  fullFlow := fullFlow
  bridge := bridge
  realization_chart := realization_chart
  tail_integrable :=
    boundary.toSectorTailIntegralBoundary realizedSupport fullFlow
  nonroot_integral_tsum :=
    boundary.toSectorNonrootIntegralTsumBoundary realizedSupport fullFlow


end
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary

end

end Boltzmann.HardSphere
