module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorMajorantMarginalMeasurability
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootJointMeasurability
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedPostL1Adapter

/-!
# The majorant measurability input as a finite family of branch conditions

The Tonelli paper-root assembly now asks for full-output measurability of the
sector majorant on the ambient configuration space, for every exact molecule,
physical support, and tail count.  On realized support that majorant is the
zero-extended supported majorant, and the supported majorant is a finite sum
over the exactly enumerated realized complement fiber of equation (5.17).
Measurability of a finite sum is measurability of each summand, so the input
reduces to one condition per discarded branch.

This module performs that reduction and exposes the resulting constructor.
The reduction is an equivalence in the direction that matters: the finite
enumeration is a genuine `Definition55FiniteEnumeration`, so nothing is lost
by asking for the branches instead of the sum.

The chain stops here, and deliberately so.  A branch of the supported
majorant is `unsignedBlock.comp` applied to a value of the
`discardedBlock` field of `Definition510Equation517PhysicalPaperRootErrorMajorantBoundary`,
and that field is a bare `Definition57LinearOperator` whose only companion is
the termwise `Definition16OperatorO1` bound.  The repository carries no
measurable structure on the Definition-5.3 truncated molecule events and no
measurability field on any Definition-5.7 linear operator, so branch
measurability cannot be derived and remains an explicit named hypothesis.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## From branch measurability to sector-majorant measurability -/

/-- Full-output measurability of the paper-root sector majorant follows from
measurability of each discarded branch of the exactly enumerated realized
complement fiber.

The sector majorant is identified with the zero-extended supported majorant
through the separately supplied equation-(5.6) full-flow bridge, the zero
extension is discharged on realized support, and the supported majorant is
the finite enumerated sum. -/
theorem
    definition536Equation517PhysicalActualErrorPaperRootSectorMajorant_measurable_of_finiteBranches
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks}
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (density : Definition57Function
      (Definition51FullConfiguration d (M.1.data.incidence.lineCount + k)))
    (branchMeasurable : ∀ fiber, Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        unsignedBlocks M support k
          ((majorants M support k
            (realizedSupport M support k)).discardedBlock fiber density)
          output)) :
    Measurable
      (fun output : Definition51FullConfiguration d
          (M.1.data.incidence.lineCount + k) ↦
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport majorants fullFlow
          M support k).physicalMajorant density output) := by
  have supported :=
    definition538PhysicalActualErrorPaperRootSupportedMajorant_full_measurable_of_finiteBranches
      (majorants M support k (realizedSupport M support k)) density
      branchMeasurable
  have zero_eq :
      definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
          sources unsignedBlocks majorants M support k =
        (majorants M support k
          (realizedSupport M support k)).supportedMajorant := by
    rw [definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant,
      dite_eq_left (realizedSupport M support k)]
  rw [←
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary.zeroExtendedMajorant_eq_sectorPhysicalMajorant
      realizedSupport fullFlow M support k, zero_eq]
  exact supported

/-! ## The cross-tail assembly from branch measurability -/

/-- The Tonelli paper-root assembly with the majorant measurability input
given one discarded branch at a time.

Only the presentation of the majorant hypothesis changes.  The supported
majorant is a finite sum over the enumerated realized complement fiber, so
this family and the previous full-output family carry the same information;
this one is stated at the granularity at which the operators are actually
supplied.  The signed actual-term family is unchanged. -/
noncomputable def
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_branchMeasurable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (realizedSupport :
      Definition538Equation517PhysicalActualErrorPaperRootRealizedSupportFamily
        sources)
    (paperRootMajorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (fullFlow :
      Definition536Equation517PhysicalActualErrorPaperRootFullFlowBridgeFamily
        realizedSupport paperRootMajorants)
    (bridge :
      Definition538Equation517ActualErrorPhysicalTonelliBridgeBoundary
        data i family
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          realizations)
    (realization_chart : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ),
      Definition538Equation517ActualErrorTailIntegralBoundary
        (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks realizedSupport paperRootMajorants fullFlow
          M support k))
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (majorantBranchMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (k : ℕ) fiber,
      Measurable
        (fun output : Definition51FullConfiguration d
            (M.1.data.incidence.lineCount + k) ↦
          unsignedBlocks M support k
            ((paperRootMajorants M support k
              (realizedSupport M support k)).discardedBlock fiber
              (fun full ↦ |definition536PreviousSignedSectorDensity data i
                (M.1.data.incidence.lineCount + k) full|))
            output))
    (actualMeasurable : ∀
        (M : Definition57ExactFError
          (parameters.definition57ParametersAt i) (i.1 + 1) s)
        (support : Definition538Equation517ActualErrorPhysicalSupport M)
        (root : MoleculeRootConfiguration d M.1.data) (k : ℕ),
      AEStronglyMeasurable
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks realizedSupport paperRootMajorants
            fullFlow)
          M support root k) volume) :
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations :=
  Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary.of_upperIntegrable_fullMeasurable
    (decomposition := decomposition) (analytic := analytic)
    compatibility realBoundary realizedSupport paperRootMajorants fullFlow
    bridge realization_chart tail_integrable upperIntegrableFamily
    (fun M support k ↦
      definition536Equation517PhysicalActualErrorPaperRootSectorMajorant_measurable_of_finiteBranches
        realizedSupport fullFlow M support k _
        (majorantBranchMeasurable M support k))
    actualMeasurable

end

end Boltzmann.HardSphere
