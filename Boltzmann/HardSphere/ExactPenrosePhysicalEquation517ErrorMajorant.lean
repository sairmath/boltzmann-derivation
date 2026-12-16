module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ActualError
public import Boltzmann.HardSphere.ExactPenroseEquation517FiniteComposition

/-!
# Strict physical error majorants for equation (5.17)

The exact-error branch of equation (5.17) is indexed by strict physical
retained classes and their genuine quotient-level discarded-complement
fibers.  This file proves the corresponding aggregate Definition-1.6(7)
estimate without selecting representatives of either quotient.

The complementary flow descends to the strict retained quotient because an
all-label-preserving molecule isomorphism preserves the complete physical
label set.  The remaining boundary is precisely the finite equation-(5.6)
expansion on the genuine physical fiber and termwise `O1` domination.  Its
finite enumeration proves all required majorant summability and justifies
left composition by the unsigned retained block.

No generic retained index, raw discarded-complement fiber, or aggregate
`O1` estimate is assumed.  A comparison theorem identifies the descended
flow with the existing literal complement-flow operator whenever a concrete
physical representative is supplied explicitly.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Complementary flow on the strict retained quotient -/

/-- The physical complementary particle subset is invariant under an
all-label-preserving molecule isomorphism. -/
theorem
    definition510Equation517ComplementParticleSubset_eq_of_physicalEquivalent
    {N : ℕ} {first second : LabeledMolecule}
    (equivalent : PhysicalLabeledMoleculeEquivalent first second) :
    definition510Equation517ComplementParticleSubset N first =
      definition510Equation517ComplementParticleSubset N second := by
  rcases equivalent with ⟨iso⟩
  apply Finset.ext
  intro label
  simp only [mem_definition510Equation517ComplementParticleSubset_iff]
  rw [iso.labelSet_eq]

/-- The literal complementary flow map is invariant under an
all-label-preserving molecule isomorphism. -/
theorem definition510Equation517ComplementFlowMap_eq_of_physicalEquivalent
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {first second : LabeledMolecule}
    (equivalent : PhysicalLabeledMoleculeEquivalent first second)
    (time : ℝ≥0) :
    definition510Equation517ComplementFlowMap truncated first time =
      definition510Equation517ComplementFlowMap truncated second time := by
  unfold definition510Equation517ComplementFlowMap
  rw [definition510Equation517ComplementParticleSubset_eq_of_physicalEquivalent
    equivalent]

/-- A raw strict physical retained representative known to lie in the exact
error branch, regarded as its canonical strict retained error class. -/
def definition510Equation517PhysicalErrorRetainedClassOfRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1) :
    Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters :=
  ⟨definition510Equation517PhysicalRetainedClass retained, isError⟩

/-- The complementary flow map descended to a strict physical exact-error
retained class.  The quotient lift is well-defined because its point map
depends only on the complete physical label set. -/
def definition510Equation517PhysicalErrorComplementFlowMap
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (time : ℝ≥0) :
    Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  Quotient.liftOn retained.1
    (fun representative ↦
      definition510Equation517ComplementFlowMap
        truncated representative.1 time)
    (fun _ _ equivalent ↦
      definition510Equation517ComplementFlowMap_eq_of_physicalEquivalent
        truncated equivalent time)

@[simp]
theorem
    definition510Equation517PhysicalErrorComplementFlowMap_ofRepresentative
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1)
    (time : ℝ≥0) :
    definition510Equation517PhysicalErrorComplementFlowMap truncated
        (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
          retained isError) time =
      definition510Equation517ComplementFlowMap
        truncated retained.1 time :=
  rfl

/-- Universal signed-fiber summability for the complementary flow descended
to one strict physical exact-error retained class. -/
def Definition510Equation517PhysicalErrorComplementFlowUniversallySummable
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (time : ℝ≥0) : Prop :=
  Definition55FlowUniversallySummable
    (definition510Equation517PhysicalErrorComplementFlowMap
      truncated retained time)

/-- The complementary truncated-flow linear operator on a strict physical
exact-error retained class. -/
def definition510Equation517PhysicalErrorComplementFlowLinearOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (time : ℝ≥0)
    (summable :
      Definition510Equation517PhysicalErrorComplementFlowUniversallySummable
        truncated retained time) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition510Equation517PhysicalErrorComplementFlowMap
      truncated retained time)
    summable

/-- At a supplied concrete physical representative, the quotient-level
operator is exactly the existing literal complement-flow operator.  The
statement introduces no representative choice: the representative is an
explicit argument and its canonical quotient class is used on the left. -/
theorem
    definition510Equation517PhysicalErrorComplementFlowLinearOperator_ofRepresentative
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1)
    (time : ℝ≥0)
    (summable :
      Definition510Equation517PhysicalErrorComplementFlowUniversallySummable
        truncated
          (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
            retained isError) time) :
    definition510Equation517PhysicalErrorComplementFlowLinearOperator
        truncated
          (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
            retained isError) time summable =
      definition510Equation517ComplementFlowLinearOperator
        truncated retained.1 time summable :=
  rfl

/-! ## Finite physical equation-(5.6) and termwise error domination -/

/-- The strict physical data needed to lift the termwise equation-(5.17)
error estimate over one retained quotient class.

The enumeration and discarded blocks live on the genuine quotient-level
fiber.  The equation-(5.6) field identifies their finite sum with the
descended complementary flow.  Thus neither majorant convergence nor the
aggregate Definition-1.6(7) estimate is a field. -/
structure Definition510Equation517PhysicalErrorMajorantBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d N)) where
  enumeration : Definition55FiniteEnumeration
    (Definition510Equation517PhysicalErrorDiscardedComplementFiber retained)
  complementFlowSummable :
    Definition510Equation517PhysicalErrorComplementFlowUniversallySummable
      truncated retained time
  discardedBlock :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber retained →
      Definition57LinearOperator (Definition51FullConfiguration d N)
  equation56 :
    definition510Equation517PhysicalErrorComplementFlowLinearOperator
        truncated retained time complementFlowSummable =
      ∑ slot : Fin enumeration.card,
        discardedBlock (enumeration.equiv slot)
  termwiseO1 : ∀ fiber,
    Definition16OperatorO1
      (definition510Equation517PhysicalErrorComplementOperators
        pairOperators retained fiber)
      (unsignedBlock.comp (discardedBlock fiber))

namespace Definition510Equation517PhysicalErrorMajorantBoundary

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {pairOperators : Definition510Equation526PhysicalErrorPairClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {pairPointwiseSummable :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators}
  {retained : Definition510Equation517PhysicalErrorRetainedClass
    N ell s parameters}
  {unsignedBlock : Definition57LinearOperator
    (Definition51FullConfiguration d N)}

/-- The majorant family on the genuine strict physical discarded-complement
fiber, in the composition order printed in equation (5.17). -/
def majorantComplementOperators
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber retained →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun fiber ↦ unsignedBlock.comp (boundary.discardedBlock fiber)

/-- Summability of the actual complement family is inherited from the full
strict physical error-pair family. -/
theorem actualComplementPointwiseSummable
    (_boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalErrorComplementOperators
        pairOperators retained) :=
  definition510Equation517Physical_errorComplementPointwiseSummable
    pairOperators pairPointwiseSummable retained

/-- The finite physical complement enumeration proves pointwise summability
of the discarded-block family. -/
theorem discardedBlockPointwiseSummable
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.discardedBlock :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration boundary.discardedBlock

/-- The same finite enumeration proves pointwise summability after left
composition by the unsigned retained block. -/
theorem majorantComplementPointwiseSummable
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.majorantComplementOperators :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration boundary.majorantComplementOperators

/-- The quotient-level physical majorant has the exact equation-(5.17)
composition order: complementary flow first, unsigned retained block second. -/
def physicalMajorant
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  unsignedBlock.comp
    (definition510Equation517PhysicalErrorComplementFlowLinearOperator
      truncated retained time boundary.complementFlowSummable)

/-- The majorant operator series equals the quotient-level physical
majorant.  The proof uses only finite equation-(5.6) algebra; it performs no
infinite-series composition. -/
theorem majorantOperatorSeries_eq_physicalMajorant
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    definition57LinearOperatorSeries boundary.majorantComplementOperators
        boundary.majorantComplementPointwiseSummable =
      boundary.physicalMajorant := by
  calc
    definition57LinearOperatorSeries boundary.majorantComplementOperators
        boundary.majorantComplementPointwiseSummable =
        definition55FiniteEnumerationLinearOperatorSum
          boundary.enumeration boundary.majorantComplementOperators :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        boundary.enumeration boundary.majorantComplementOperators).symm
    _ = unsignedBlock.comp
          (definition55FiniteEnumerationLinearOperatorSum
            boundary.enumeration boundary.discardedBlock) := by
      rw [definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum]
      rfl
    _ = boundary.physicalMajorant := by
      apply congrArg (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦ unsignedBlock.comp operator)
      simpa [definition55FiniteEnumerationLinearOperatorSum] using
        boundary.equation56.symm

/-- For a concrete representative used to form the strict retained class,
the same series identity has the literal complement-flow operator from the
paper-facing equation-(5.17) API on its right-hand side. -/
theorem majorantOperatorSeries_eq_literalPhysicalMajorant
    {retainedRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        N ell s parameters}
    {isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retainedRepresentative.1}
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable
        (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
          retainedRepresentative isError)
        unsignedBlock) :
    definition57LinearOperatorSeries boundary.majorantComplementOperators
        boundary.majorantComplementPointwiseSummable =
      unsignedBlock.comp
        (definition510Equation517ComplementFlowLinearOperator
          truncated retainedRepresentative.1 time
            boundary.complementFlowSummable) := by
  exact boundary.majorantOperatorSeries_eq_physicalMajorant

/-- Termwise Definition-1.6(7) domination on the genuine strict physical
fiber lifts to the actual retained error operator.  The aggregate estimate
is a theorem, not a field of the boundary. -/
theorem retainedActualErrorOperator_O1_physicalMajorant
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable retained
        unsignedBlock) :
    Definition16OperatorO1
      (definition510Equation517PhysicalRetainedActualErrorOperator
        pairOperators pairPointwiseSummable retained)
      boundary.physicalMajorant := by
  have seriesO1 := definition16OperatorO1_linearOperatorSeries
    (definition510Equation517PhysicalErrorComplementOperators
      pairOperators retained)
    boundary.majorantComplementOperators boundary.termwiseO1
    boundary.actualComplementPointwiseSummable
    boundary.majorantComplementPointwiseSummable
  rw [boundary.majorantOperatorSeries_eq_physicalMajorant] at seriesO1
  exact seriesO1

/-- The aggregate strict physical error estimate, stated directly with the
literal complementary flow attached to an explicitly supplied retained
representative. -/
theorem retainedActualErrorOperator_O1_literalPhysicalMajorant
    {retainedRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        N ell s parameters}
    {isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retainedRepresentative.1}
    (boundary : Definition510Equation517PhysicalErrorMajorantBoundary
      truncated time pairOperators pairPointwiseSummable
        (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
          retainedRepresentative isError)
        unsignedBlock) :
    Definition16OperatorO1
      (definition510Equation517PhysicalRetainedActualErrorOperator
        pairOperators pairPointwiseSummable
          (definition510Equation517PhysicalErrorRetainedClassOfRepresentative
            retainedRepresentative isError))
      (unsignedBlock.comp
        (definition510Equation517ComplementFlowLinearOperator
          truncated retainedRepresentative.1 time
            boundary.complementFlowSummable)) := by
  exact boundary.retainedActualErrorOperator_O1_physicalMajorant

end Definition510Equation517PhysicalErrorMajorantBoundary

end

end Boltzmann.HardSphere
