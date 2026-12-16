module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootSupport

/-!
# Local paper-root support and full-flow frontier for equation (5.17)

This module characterizes the actual-error retained support by an explicit
equation-(5.25) paper-root source whose forward pair has the prescribed
retained projection.  At one fixed realized retained class, it also isolates
the exact extra coverage needed to pull the broad strict physical
equation-(5.6) boundary back to the paper-root complement fiber.

The coverage condition is local to that one retained fiber: every broad
complement above it must lie in the paper-root forward range.  The resulting
constructors produce the support-only paper-root majorant and its full-flow
bridge from a supplied broad equation-(5.6) boundary.  Nothing here constructs
an equation-(5.25) source, proves the local coverage condition, or asserts
surjectivity onto the broad pair carrier.  In particular, this module does not
provide a global equation-(5.6) inhabitant.
-/

@[expose] public section

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-- A genuinely generated paper-root created class constructs realized
support for the literal actual-error retained class as soon as its retained
projection is that class.  No normalization-to-support implication is used. -/
private theorem actualErrorHasPaperRootRealizedSupport_of_created_retained_eq
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      (M.1.data.incidence.lineCount + k) (i.1 + 1) s
        (parameters48.definition57ParametersAt i)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
    (retained_eq :
      definition510Equation517PhysicalPairClassToRetainedClass
          (definition510Equation526PhysicalPaperRootForwardMap
            source.core.two_le_Lambda createdClass) =
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k).1) :
    Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
      M support k source := by
  let broadPair :=
    definition510Equation526PhysicalPaperRootForwardMap
      source.core.two_le_Lambda createdClass
  have broadError :
      Definition510Equation526PhysicalPairClassIsError broadPair := by
    apply
      (definition510Equation517PhysicalPairRetainedClass_isError_iff
        broadPair).mp
    rw [retained_eq]
    exact
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k).2
  let realizedPair :
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        (M.1.data.incidence.lineCount + k) (i.1 + 1) s
          (parameters48.definition57ParametersAt i)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k)
          source.core.two_le_Lambda :=
    ⟨broadPair, ⟨createdClass, rfl⟩⟩
  let realizedError :
      Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
        (M.1.data.incidence.lineCount + k) (i.1 + 1) s
          (parameters48.definition57ParametersAt i)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k)
          source.core.two_le_Lambda :=
    ⟨realizedPair, broadError⟩
  refine ⟨realizedError, ?_⟩
  apply Subtype.ext
  exact retained_eq

/-- Exact source-image criterion: realized support is equivalent to the
existence of a paper-root created class whose forward pair has precisely the
literal actual-error retained coordinate. -/
private theorem actualErrorHasPaperRootRealizedSupport_iff_exists_created_retained_eq
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)) :
    Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source ↔
      ∃ createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
          (M.1.data.incidence.lineCount + k) (i.1 + 1) s
            (parameters48.definition57ParametersAt i)
            (definition536Equation517PhysicalActualError_rootCount_le_ambient
              M k),
        definition510Equation517PhysicalPairClassToRetainedClass
            (definition510Equation526PhysicalPaperRootForwardMap
              source.core.two_le_Lambda createdClass) =
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k).1 := by
  constructor
  · intro realizedSupport
    rcases realizedSupport with ⟨realizedError, retained_eq⟩
    rcases realizedError.1.2 with ⟨createdClass, created_eq⟩
    refine ⟨createdClass, ?_⟩
    rw [created_eq]
    exact congrArg Subtype.val retained_eq
  · rintro ⟨createdClass, retained_eq⟩
    exact actualErrorHasPaperRootRealizedSupport_of_created_retained_eq
      M support k source createdClass retained_eq

/-- The same exact criterion stated on the concrete equation-(5.25)
paper-root source carrier rather than its created-class image. -/
theorem
    definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport_iff_exists_equation525Source_retained_eq
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)) :
    Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport
        M support k source ↔
      ∃ sourceClass :
          Definition510Equation525PhysicalPaperRootExtensionalSourceClass
            (M.1.data.incidence.lineCount + k) (i.1 + 1) s
              (parameters48.definition57ParametersAt i)
              (definition536Equation517PhysicalActualError_rootCount_le_ambient
                M k),
        definition510Equation517PhysicalPairClassToRetainedClass
            (definition510Equation526PhysicalPaperRootForwardMap
              source.core.two_le_Lambda
              (definition510Equation525PhysicalPaperRootExtensionalEquiv
                (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
                  (N := M.1.data.incidence.lineCount + k)
                  (ell := i.1 + 1) (s := s)
                  (parameters := parameters48.definition57ParametersAt i)
                  (s_le_N :=
                    definition536Equation517PhysicalActualError_rootCount_le_ambient
                      M k)) sourceClass)) =
          (definition536Equation517PhysicalActualErrorRetainedClass
            M support.1 support.2 k).1 := by
  let sourceCreatedEquiv :=
    definition510Equation525PhysicalPaperRootExtensionalEquiv
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := M.1.data.incidence.lineCount + k)
        (ell := i.1 + 1) (s := s)
        (parameters := parameters48.definition57ParametersAt i)
        (s_le_N :=
          definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k))
  rw [actualErrorHasPaperRootRealizedSupport_iff_exists_created_retained_eq]
  constructor
  · rintro ⟨createdClass, retained_eq⟩
    refine ⟨sourceCreatedEquiv.symm createdClass, ?_⟩
    change
      definition510Equation517PhysicalPairClassToRetainedClass
          (definition510Equation526PhysicalPaperRootForwardMap
            source.core.two_le_Lambda
            (sourceCreatedEquiv (sourceCreatedEquiv.symm createdClass))) = _
    rw [sourceCreatedEquiv.apply_symm_apply]
    exact retained_eq
  · rintro ⟨sourceClass, retained_eq⟩
    exact ⟨sourceCreatedEquiv sourceClass, retained_eq⟩

/-! ## The exact local coverage needed by the full-flow bridge -/

/-- Forget paper-root range evidence from one realized error complement.
This is a local map above a fixed retained class, not a broad pair-coverage
claim. -/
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

/-- Local source coverage above one retained class.  It says exactly that
every strict physical discarded complement over this retained class is the
projection of a paper-root source-realized pair. -/
def Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ parameters.Lambda}
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda) : Prop :=
  Function.Surjective (realizedErrorComplementToBroad retained)

private def realizedErrorComplementEquivBroad
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ parameters.Lambda}
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda)
    (coverage :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
        retained) :
    Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
        two_le_Lambda retained ≃
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained.1 :=
  Equiv.ofBijective (realizedErrorComplementToBroad retained)
    ⟨realizedErrorComplementToBroad_injective retained, coverage⟩

/-- Local complement coverage is exactly pointwise membership of every
broad complement pair in the paper-root forward source range. -/
theorem
    definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad_iff_all_mem_forwardRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {two_le_Lambda : 2 ≤ parameters.Lambda}
    (retained : Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
      N ell s parameters s_le_N two_le_Lambda) :
    Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
        retained ↔
      ∀ fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
          retained.1,
        fiber.1.1 ∈ Set.range
          (definition510Equation526PhysicalPaperRootForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) := by
  constructor
  · intro coverage fiber
    rcases coverage fiber with ⟨realized, equality⟩
    have inRange :
        (realizedErrorComplementToBroad retained realized).1.1 ∈ Set.range
          (definition510Equation526PhysicalPaperRootForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) :=
      realized.1.1.2
    rw [equality] at inRange
    exact inRange
  · intro allInRange fiber
    let realizedPair :
        Definition510Equation526PhysicalPaperRootRealizedPairClass
          N ell s parameters s_le_N two_le_Lambda :=
      ⟨fiber.1.1, allInRange fiber⟩
    let realizedError :
        Definition510Equation517PhysicalPaperRootRealizedErrorPairClass
          N ell s parameters s_le_N two_le_Lambda :=
      ⟨realizedPair, fiber.1.2⟩
    let realized :
        Definition510Equation517PhysicalPaperRootRealizedErrorComplementFiber
          two_le_Lambda retained :=
      ⟨realizedError, fiber.2⟩
    refine ⟨realized, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Pull a complete broad physical equation-(5.6) error boundary back along
local realized-fiber coverage.  The resulting paper-root boundary has no
extra termwise premise. -/
def
    definition510Equation517PhysicalPaperRootErrorMajorant_of_broadEquation56_and_localCoverage
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (broadEquation56 : Definition510Equation517PhysicalErrorMajorantBoundary
      (family.truncated N) parameters48.tau
      source.physicalErrorPairOperators
      source.physicalErrorPairOperators_pointwiseSummable retained.1
      unsignedBlock)
    (coverage :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
        retained) :
    Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock := by
  let reindex := realizedErrorComplementEquivBroad retained coverage
  exact
    { enumeration :=
        { card := broadEquation56.enumeration.card
          equiv := broadEquation56.enumeration.equiv.trans reindex.symm }
      discardedBlock := fun fiber ↦
        broadEquation56.discardedBlock (reindex fiber)
      termwiseO1 := by
        intro fiber
        exact broadEquation56.termwiseO1 (reindex fiber) }

/-- A broad strict physical equation-(5.6) boundary descends to the
paper-root full-flow bridge exactly when its fixed-retained complement fiber
is covered by source-realized pairs and the discarded blocks agree under
that local reindexing.  This requires no global broad pair surjectivity. -/
private theorem paperRootErrorFullFlow_of_broadEquation56_and_localCoverage
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (majorant : Definition510Equation517PhysicalPaperRootErrorMajorantBoundary
      source retained unsignedBlock)
    (broadEquation56 : Definition510Equation517PhysicalErrorMajorantBoundary
      (family.truncated N) parameters48.tau
      source.physicalErrorPairOperators
      source.physicalErrorPairOperators_pointwiseSummable retained.1
      unsignedBlock)
    (coverage :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
        retained)
    (discardedBlock_eq : ∀ fiber,
      majorant.discardedBlock fiber =
        broadEquation56.discardedBlock
          (realizedErrorComplementEquivBroad retained coverage fiber)) :
    Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
      majorant := by
  let reindex := realizedErrorComplementEquivBroad retained coverage
  let paperSummable : Definition57PointwiseSummableLinearOperatorFamily
      majorant.discardedBlock :=
    definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
      majorant.enumeration majorant.discardedBlock
  let broadSummable : Definition57PointwiseSummableLinearOperatorFamily
      broadEquation56.discardedBlock :=
    broadEquation56.discardedBlockPointwiseSummable
  have series_eq :
      definition57LinearOperatorSeries majorant.discardedBlock
          paperSummable =
        definition57LinearOperatorSeries broadEquation56.discardedBlock
          broadSummable := by
    apply LinearMap.ext
    intro density
    funext output
    change (∑' fiber, majorant.discardedBlock fiber density output) =
      ∑' fiber, broadEquation56.discardedBlock fiber density output
    calc
      (∑' fiber, majorant.discardedBlock fiber density output) =
          ∑' fiber,
            broadEquation56.discardedBlock (reindex fiber) density output := by
        apply tsum_congr
        intro fiber
        exact congrArg
          (fun operator : Definition57LinearOperator
              (Definition51FullConfiguration d N) ↦
            operator density output)
          (discardedBlock_eq fiber)
      _ = ∑' fiber,
          broadEquation56.discardedBlock fiber density output :=
        reindex.tsum_eq
          (fun fiber ↦ broadEquation56.discardedBlock fiber density output)
  refine
    { complementFlowSummable := broadEquation56.complementFlowSummable
      equation56 := ?_ }
  calc
    definition510Equation517PhysicalErrorComplementFlowLinearOperator
        (family.truncated N) retained.1 parameters48.tau
          broadEquation56.complementFlowSummable =
      definition55FiniteEnumerationLinearOperatorSum
        broadEquation56.enumeration broadEquation56.discardedBlock := by
      simpa [definition55FiniteEnumerationLinearOperatorSum] using
        broadEquation56.equation56
    _ = definition57LinearOperatorSeries broadEquation56.discardedBlock
        broadSummable :=
      definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        broadEquation56.enumeration broadEquation56.discardedBlock
    _ = definition57LinearOperatorSeries majorant.discardedBlock
        paperSummable := series_eq.symm
    _ = definition55FiniteEnumerationLinearOperatorSum majorant.enumeration
        majorant.discardedBlock :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        majorant.enumeration majorant.discardedBlock).symm
    _ = majorant.supportedDiscardedBlockOperator := rfl

/-- Combined exact endpoint: one complete broad physical equation-(5.6)
boundary plus fixed-retained source coverage constructs both the support-only
paper-root majorant and its full-flow bridge. -/
theorem
    definition510Equation517PhysicalPaperRootErrorFullFlowBridge_of_broadEquation56_and_localCoverage
    {d s : ℕ} {parameters48 : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters48}
    {i : Fin parameters48.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N}
    {retained :
      Definition510Equation517PhysicalPaperRootRealizedErrorRetainedClass
        N (i.1 + 1) s (parameters48.definition57ParametersAt i) s_le_N
          source.core.two_le_Lambda}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)}
    (broadEquation56 : Definition510Equation517PhysicalErrorMajorantBoundary
      (family.truncated N) parameters48.tau
      source.physicalErrorPairOperators
      source.physicalErrorPairOperators_pointwiseSummable retained.1
      unsignedBlock)
    (coverage :
      Definition510Equation517PhysicalPaperRootRealizedErrorComplementCoversBroad
        retained) :
    Definition510Equation517PhysicalPaperRootErrorFullFlowBridge
      (definition510Equation517PhysicalPaperRootErrorMajorant_of_broadEquation56_and_localCoverage
        broadEquation56 coverage) := by
  apply paperRootErrorFullFlow_of_broadEquation56_and_localCoverage
    (definition510Equation517PhysicalPaperRootErrorMajorant_of_broadEquation56_and_localCoverage
      broadEquation56 coverage)
    broadEquation56 coverage
  intro fiber
  rfl

end

end Boltzmann.HardSphere
