module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootBroadOrbitAssembly

/-!
# Generic physical Tonelli assembly from paper-root provenance

The support-aware paper-root actual-error assembly contains a finite
equation-(5.6) majorant only on the exact paper-root realized complement
fiber.  The generic physical assembly instead stores an explicit finite
enumeration and termwise majorant on the complete strict physical complement
fiber.  This module supplies the exact zero-extension bridge between them.

Every broad strict physical error-complement fiber is unconditionally finite
by the shared anchored-discarded-carrier theorem.  This module extracts a
private duplicate-free enumeration of that literal fiber.  A paper-root
discarded block is used on the forward range and zero off that range.  The
physical pair operator also vanishes off the range, so termwise `O1` extends
without a coverage assumption.  Injectivity of the realized-to-broad
inclusion and the paper-root full-flow equation-(5.6) identity give the broad
equation-(5.6) sum.  The resulting generic sectors are the same local sectors
as the paper-root family, allowing the Tonelli bridge, chart, tail
integrability, and nonroot integral--series boundary to transport exactly.

The broad enumeration is constructed from finiteness of the broad fiber; it
is not inferred from the realized enumeration and does not identify the two
carriers.  No surjectivity, placement coverage, orbit constancy, or new
`FullFlow` premise is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private def realizedErrorComplementToBroad
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ parameters.Lambda}
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda)
    (fiber : Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
      two_le_Lambda retained) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
      retained.1 :=
  ⟨⟨fiber.1.1.1, fiber.1.2⟩, fiber.2⟩

private theorem realizedErrorComplementToBroad_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ parameters.Lambda}
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :
    Function.Injective (realizedErrorComplementToBroad retained) := by
  intro first second equality
  have broadErrorEquality := congrArg
    (fun fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained.1 ↦ fiber.1) equality
  have broadPairEquality := congrArg
    (fun pair : Definition510Equation526PhysicalErrorPairClass
        N ell s parameters ↦ pair.1) broadErrorEquality
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact broadPairEquality

private noncomputable def physicalErrorDiscardedComplementFiberEnumeration
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition55FiniteEnumeration
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained) := by
  letI : Finite
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained) :=
    definition510Equation517PhysicalErrorDiscardedComplementFiber_finite
      retained
  letI : Fintype
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained) :=
    Fintype.ofFinite _
  exact {
    card := Fintype.card
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber retained)
    equiv := (Fintype.equivFin
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained)).symm
  }

private noncomputable def paperRootBroadDiscardedBlock
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda)
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
      retained.1) :
    Definition57LinearOperator (Definition51FullConfiguration d N) := by
  classical
  exact if inRange : fiber.1.1 ∈ Set.range
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N) source.core.two_le_Lambda) then
    majorant.discardedBlock
      ⟨⟨⟨fiber.1.1, inRange⟩, fiber.1.2⟩, fiber.2⟩
  else
    0

private theorem paperRootBroadDiscardedBlock_inclusion
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda)
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (fiber : Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
      source.core.two_le_Lambda retained) :
    paperRootBroadDiscardedBlock source retained majorant
        (realizedErrorComplementToBroad retained fiber) =
      majorant.discardedBlock fiber := by
  simp [paperRootBroadDiscardedBlock, realizedErrorComplementToBroad]

private theorem paperRootBroadDiscardedBlock_eq_zero_of_not_range
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda)
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
      retained.1)
    (notInRange : fiber.1.1 ∉ Set.range
      (definition510Equation526PhysicalPaperRootForwardMap
        (N := N) (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N := s_le_N) source.core.two_le_Lambda)) :
    paperRootBroadDiscardedBlock source retained majorant fiber = 0 := by
  simp [paperRootBroadDiscardedBlock, notInRange]

private noncomputable def physicalErrorMajorantOfPaperRoot
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N)
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
        source.core.two_le_Lambda)
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (fullFlow : Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
      majorant)
    (enumeration : Definition55FiniteEnumeration
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained.1)) :
    Definition510Equation517PhysicalErrorMajorantBoundary
      (family.truncated N) parameters48.tau
      source.physicalErrorPairOperators
      source.physicalErrorPairOperators_pointwiseSummable retained.1
      unsignedBlock where
  enumeration := enumeration
  complementFlowSummable := fullFlow.complementFlowSummable
  discardedBlock := paperRootBroadDiscardedBlock source retained majorant
  equation56 := by
    let broadBlock := paperRootBroadDiscardedBlock source retained majorant
    let inclusion := realizedErrorComplementToBroad retained
    have inclusion_injective : Function.Injective inclusion :=
      realizedErrorComplementToBroad_injective retained
    have series_eq :
        definition57LinearOperatorSeries majorant.discardedBlock
            (definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
              majorant.enumeration majorant.discardedBlock) =
          definition57LinearOperatorSeries broadBlock
            (definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
              enumeration broadBlock) := by
      apply LinearMap.ext
      intro density
      funext output
      rw [definition57LinearOperatorSeries_apply,
        definition57LinearOperatorSeries_apply]
      have support : Function.support (fun fiber :
          Definition510Equation517PhysicalErrorDiscardedComplementFiber
            retained.1 ↦ broadBlock fiber density output) ⊆
          Set.range inclusion := by
        intro fiber nonzero
        by_cases inRange : fiber.1.1 ∈ Set.range
            (definition510Equation526PhysicalPaperRootForwardMap
              (N := N) (ell := i.1 + 1) (s := s)
              (parameters := parameters48.definition57ParametersAt i)
              (s_le_N := s_le_N) source.core.two_le_Lambda)
        · let realizedPair :
              Definition510Equation526PhysicalPaperRootRealizedPairClass
                N (i.1 + 1) s (parameters48.definition57ParametersAt i)
                  s_le_N source.core.two_le_Lambda :=
            ⟨fiber.1.1, inRange⟩
          let realizedError :
              Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
                N (i.1 + 1) s (parameters48.definition57ParametersAt i)
                  s_le_N source.core.two_le_Lambda :=
            ⟨realizedPair, fiber.1.2⟩
          let realizedFiber :
              Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
                source.core.two_le_Lambda retained :=
            ⟨realizedError, fiber.2⟩
          exact ⟨realizedFiber, rfl⟩
        · exfalso
          apply nonzero
          change paperRootBroadDiscardedBlock source retained majorant fiber
              density output = 0
          rw [paperRootBroadDiscardedBlock_eq_zero_of_not_range
            source retained majorant fiber inRange]
          rfl
      calc
        (∑' fiber, majorant.discardedBlock fiber density output) =
            ∑' fiber, broadBlock (inclusion fiber) density output := by
          apply tsum_congr
          intro fiber
          exact congrArg
            (fun operator : Definition57LinearOperator
                (Definition51FullConfiguration d N) ↦ operator density output)
            (paperRootBroadDiscardedBlock_inclusion
              source retained majorant fiber).symm
        _ = ∑' fiber, broadBlock fiber density output :=
          inclusion_injective.tsum_eq support
    calc
      definition510Equation517PhysicalErrorComplementFlowLinearOperator
          (family.truncated N) retained.1 parameters48.tau
            fullFlow.complementFlowSummable =
        majorant.supportedDiscardedBlockOperator := fullFlow.equation56
      _ = definition57LinearOperatorSeries majorant.discardedBlock
            (definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
              majorant.enumeration majorant.discardedBlock) :=
        definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
          majorant.enumeration majorant.discardedBlock
      _ = definition57LinearOperatorSeries broadBlock
            (definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
              enumeration broadBlock) := series_eq
      _ = definition55FiniteEnumerationLinearOperatorSum enumeration broadBlock :=
        (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
          enumeration broadBlock).symm
  termwiseO1 := by
    classical
    intro fiber
    by_cases inRange : fiber.1.1 ∈ Set.range
        (definition510Equation526PhysicalPaperRootForwardMap
          (N := N) (ell := i.1 + 1) (s := s)
          (parameters := parameters48.definition57ParametersAt i)
          (s_le_N := s_le_N) source.core.two_le_Lambda)
    · let realizedPair :
          Definition510Equation526PhysicalPaperRootRealizedPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N source.core.two_le_Lambda :=
        ⟨fiber.1.1, inRange⟩
      let realizedError :
          Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
            N (i.1 + 1) s (parameters48.definition57ParametersAt i)
              s_le_N source.core.two_le_Lambda :=
        ⟨realizedPair, fiber.1.2⟩
      let realizedFiber :
          Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
            source.core.two_le_Lambda retained :=
        ⟨realizedError, fiber.2⟩
      have actual_eq :
          definition510Equation517PhysicalErrorComplementOperators
              source.physicalErrorPairOperators retained.1 fiber =
            source.definition510Equation517PhysicalPaperRootRealizedErrorComplementOperators
              retained realizedFiber := by
        rfl
      have block_eq :
          paperRootBroadDiscardedBlock source retained majorant fiber =
            majorant.discardedBlock realizedFiber := by
        simp [paperRootBroadDiscardedBlock, inRange, realizedFiber,
          realizedError, realizedPair]
      rw [actual_eq, block_eq]
      exact majorant.termwiseO1 realizedFiber
    · have actual_zero :
          definition510Equation517PhysicalErrorComplementOperators
              source.physicalErrorPairOperators retained.1 fiber = 0 := by
        change source.physicalPairOperators fiber.1.1 = 0
        exact source.physicalPairOperators_eq_zero_of_not_mem_paperRoot_range
          fiber.1.1 inRange
      rw [actual_zero,
        paperRootBroadDiscardedBlock_eq_zero_of_not_range
          source retained majorant fiber inRange]
      intro density output
      simp

private noncomputable def physicalErrorMajorantsOfPaperRoot
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (paperRoot :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (broadEnumeration : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
      Definition55FiniteEnumeration
        (Definition510Equation517PhysicalErrorDiscardedComplementFiber
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k))) :
    Definition536Equation517PhysicalActualErrorMajorantBoundaryFamily
      sources unsignedBlocks :=
  fun M support k ↦
    physicalErrorMajorantOfPaperRoot
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient M k))
      (definition536Equation517PhysicalActualErrorPaperRootRealizedRetainedClass
        M support k
          (sources (M.1.data.incidence.lineCount + k)
            (definition536Equation517PhysicalActualError_rootCount_le_ambient
              M k))
          (paperRoot.realizedSupport M support k))
      (paperRoot.paperRootMajorants M support k
        (paperRoot.realizedSupport M support k))
      (paperRoot.fullFlow M support k)
      (broadEnumeration M support k)

private theorem sectorsOfPaperRoot_eq
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (paperRoot :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (broadEnumeration : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
      Definition55FiniteEnumeration
        (Definition510Equation517PhysicalErrorDiscardedComplementFiber
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k))) :
    definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
        sources unsignedBlocks
          (physicalErrorMajorantsOfPaperRoot paperRoot broadEnumeration) =
      definition536Equation517PhysicalActualErrorPaperRootSectorFamily
        sources unsignedBlocks paperRoot.realizedSupport
          paperRoot.paperRootMajorants paperRoot.fullFlow := by
  funext M support k
  rfl

namespace
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary

/-- Construct the generic physical actual-error Tonelli assembly from the
paper-root Tonelli assembly.  Every required broad strict physical
error-complement enumeration is generated internally from the exact fiber's
unconditional finiteness.

The paper-root discarded blocks are extended by zero off the exact source
range.  All other generic assembly fields are transported through the exact
equality of the generated generic sectors with the paper-root sectors. -/
noncomputable def of_paperRoot
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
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
    (paperRoot :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations := by
  let broadEnumeration : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
      Definition55FiniteEnumeration
        (Definition510Equation517PhysicalErrorDiscardedComplementFiber
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k)) :=
    fun M support k ↦
      physicalErrorDiscardedComplementFiberEnumeration
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k)
  let physicalErrorMajorants :=
    physicalErrorMajorantsOfPaperRoot paperRoot broadEnumeration
  have sectors_eq :
      definition536Equation517PhysicalActualErrorSectorFamilyOfMajorants
          sources unsignedBlocks physicalErrorMajorants =
        definition536Equation517PhysicalActualErrorPaperRootSectorFamily
          sources unsignedBlocks paperRoot.realizedSupport
            paperRoot.paperRootMajorants paperRoot.fullFlow :=
    sectorsOfPaperRoot_eq paperRoot broadEnumeration
  refine
    { physicalErrorMajorants := physicalErrorMajorants
      bridge := ?_
      realization_chart := paperRoot.realization_chart
      tail_integrable := ?_
      nonroot_integral_tsum := ?_ }
  · rw [sectors_eq]
    exact paperRoot.bridge
  · intro M support k
    rw [sectors_eq]
    exact paperRoot.tail_integrable M support k
  · intro M support root
    rw [sectors_eq]
    exact paperRoot.nonroot_integral_tsum M support root

end
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary

/-- The paper-root regular source bridge, actual class-first boundary, and
paper-root actual Tonelli assembly construct the physical equation-(5.39)
orbit boundary.  Broad complement enumerations are generated internally from
the exact fibers' unconditional finiteness.

This endpoint genuinely removes the generic `actualAssembly` argument by
constructing it with `of_paperRoot`, and it has no separate enumeration
premise.  The source-derived generic actual-error orbit remains the literal
orbit in the conclusion. -/
theorem
    definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies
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
    {z : PaperConfiguration d s}
    (regularBridge :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (actualClassFirst :
      Definition538PhysicalPaperRootActualErrorClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (paperRoot :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations) :
    Definition512Equation539PhysicalOrbitAssemblyBoundary data decomposition
      analytic compatibility realBoundary i s penrose
        (definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations
              (Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot
                paperRoot)) z :=
  definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst
    regularBridge actualClassFirst

end

end Boltzmann.HardSphere
