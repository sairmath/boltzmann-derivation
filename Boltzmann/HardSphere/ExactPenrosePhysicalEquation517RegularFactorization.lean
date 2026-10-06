module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ErrorMajorant

/-!
# Strict physical regular factorization in equation (5.17)

The regular branch of equation (5.17) is indexed by strict physical retained
classes and their genuine quotient-level discarded-complement fibers.  This
file isolates the exact finite equation-(5.6) input which identifies the
source operator over one such fiber with the retained Penrose block composed
after the complementary truncated flow.

The complementary flow descends to the strict regular retained quotient
because an all-label-preserving molecule isomorphism preserves the complete
physical label set.  A local boundary then contains a duplicate-free finite
enumeration of the genuine quotient fiber, one discarded block per fiber
point, the finite equation-(5.6) identity, and the termwise factorization of
the actual regular pair operator.  The aggregate factorization and its
summability are proved from those fields.

A family boundary supplies the local data for every retained regular class.
It yields the exact operator-series collapse from strict regular pair classes
to the factorized retained family.  It does not construct the Penrose block,
the discarded blocks, the finite enumeration, or the central termwise
factorization; those are precisely the remaining geometric and dynamical
inputs.  No representative is selected from a quotient, and no error,
integration, factorial, covariance, or equation-(5.32) claim is made here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Complementary flow on the strict regular retained quotient -/

/-- A raw strict physical retained representative known to lie in the
regular branch, regarded as its canonical strict regular retained class. -/
def definition510Equation517PhysicalRegularRetainedClassOfRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1) :
    Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters :=
  ⟨definition510Equation517PhysicalRetainedClass retained, isRegular⟩

/-- The complementary flow map descended to one strict physical regular
retained class. -/
def definition510Equation517PhysicalRegularComplementFlowMap
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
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
    definition510Equation517PhysicalRegularComplementFlowMap_ofRepresentative
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1)
    (time : ℝ≥0) :
    definition510Equation517PhysicalRegularComplementFlowMap truncated
        (definition510Equation517PhysicalRegularRetainedClassOfRepresentative
          retained isRegular) time =
      definition510Equation517ComplementFlowMap
        truncated retained.1 time :=
  rfl

/-- Universal signed-fiber summability for the complementary flow attached
to one strict physical regular retained class. -/
def Definition510Equation517PhysicalRegularComplementFlowUniversallySummable
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (time : ℝ≥0) : Prop :=
  Definition55FlowUniversallySummable
    (definition510Equation517PhysicalRegularComplementFlowMap
      truncated retained time)

/-- The complementary truncated-flow linear operator on a strict physical
regular retained class. -/
def definition510Equation517PhysicalRegularComplementFlowLinearOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (time : ℝ≥0)
    (summable :
      Definition510Equation517PhysicalRegularComplementFlowUniversallySummable
        truncated retained time) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition510Equation517PhysicalRegularComplementFlowMap
      truncated retained time)
    summable

/-- At an explicitly supplied representative, the quotient-level regular
complement flow is the literal complement-flow operator. -/
theorem
    definition510Equation517PhysicalRegularComplementFlowLinearOperator_ofRepresentative
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (isRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1)
    (time : ℝ≥0)
    (summable :
      Definition510Equation517PhysicalRegularComplementFlowUniversallySummable
        truncated
          (definition510Equation517PhysicalRegularRetainedClassOfRepresentative
            retained isRegular) time) :
    definition510Equation517PhysicalRegularComplementFlowLinearOperator
        truncated
          (definition510Equation517PhysicalRegularRetainedClassOfRepresentative
            retained isRegular) time summable =
      definition510Equation517ComplementFlowLinearOperator
        truncated retained.1 time summable :=
  rfl

/-! ## Local finite equation-(5.6) and regular pair factorization -/

/-- Exact local data needed to factor the genuine strict physical regular
fiber over one retained class.

The equation-(5.6) field is stated on the same quotient-level fiber that
indexes the actual pair operators.  The final field is the missing central
termwise identity: the actual source pair operator is the retained Penrose
block composed after its discarded-complement block. -/
structure Definition510Equation517PhysicalRegularFactorizationBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) where
  enumeration : Definition55FiniteEnumeration
    (Definition510Equation517PhysicalRegularDiscardedComplementFiber retained)
  complementFlowSummable :
    Definition510Equation517PhysicalRegularComplementFlowUniversallySummable
      truncated retained time
  discardedBlock :
    Definition510Equation517PhysicalRegularDiscardedComplementFiber retained →
      Definition57LinearOperator (Definition51FullConfiguration d N)
  equation56 :
    definition510Equation517PhysicalRegularComplementFlowLinearOperator
        truncated retained time complementFlowSummable =
      ∑ slot : Fin enumeration.card,
        discardedBlock (enumeration.equiv slot)
  pairTermFactorization : ∀ fiber,
    definition510Equation517PhysicalRegularComplementOperators
        pairOperators retained fiber =
      (penroseBlock retained).comp (discardedBlock fiber)

namespace Definition510Equation517PhysicalRegularFactorizationBoundary

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {pairOperators : Definition510Equation526PhysicalRegularPairClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {pairPointwiseSummable :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {retained : Definition510Equation517PhysicalRegularRetainedClass
    N ell s parameters}

/-- The factorized retained operator has the exact composition order printed
in equation (5.17): complementary flow first, retained Penrose block second. -/
def physicalRetainedOperator
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (penroseBlock retained).comp
    (definition510Equation517PhysicalRegularComplementFlowLinearOperator
      truncated retained time boundary.complementFlowSummable)

/-- The finite complement enumeration proves pointwise summability of the
discarded-block family. -/
theorem discardedBlockPointwiseSummable
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.discardedBlock :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration boundary.discardedBlock

/-- The finite complement enumeration also proves pointwise summability after
left composition by the retained Penrose block. -/
theorem factorizedComplementPointwiseSummable
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber ↦
        (penroseBlock retained).comp (boundary.discardedBlock fiber)) :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    boundary.enumeration
      (fun fiber ↦
        (penroseBlock retained).comp (boundary.discardedBlock fiber))

/-- Summability of the actual regular complement family is inherited from
the complete strict regular pair family. -/
theorem actualComplementPointwiseSummable
    (_boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalRegularComplementOperators
        pairOperators retained) :=
  definition510Equation517Physical_regularComplementPointwiseSummable
    pairOperators pairPointwiseSummable retained

/-- The finite factorized complement series equals the retained Penrose block
composed after the quotient-level physical complementary flow. -/
theorem factorizedComplementOperatorSeries_eq_physicalRetainedOperator
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    definition57LinearOperatorSeries
        (fun fiber ↦
          (penroseBlock retained).comp (boundary.discardedBlock fiber))
        boundary.factorizedComplementPointwiseSummable =
      boundary.physicalRetainedOperator := by
  calc
    definition57LinearOperatorSeries
        (fun fiber ↦
          (penroseBlock retained).comp (boundary.discardedBlock fiber))
        boundary.factorizedComplementPointwiseSummable =
        definition55FiniteEnumerationLinearOperatorSum boundary.enumeration
          (fun fiber ↦
            (penroseBlock retained).comp
              (boundary.discardedBlock fiber)) :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        boundary.enumeration
          (fun fiber ↦
            (penroseBlock retained).comp
              (boundary.discardedBlock fiber))).symm
    _ = (penroseBlock retained).comp
          (definition55FiniteEnumerationLinearOperatorSum
            boundary.enumeration boundary.discardedBlock) := by
      rw [definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum]
    _ = boundary.physicalRetainedOperator := by
      apply congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          (penroseBlock retained).comp operator)
      simpa [definition55FiniteEnumerationLinearOperatorSum] using
        boundary.equation56.symm

/-- The actual regular pair operators over the genuine complement fiber sum
to the factorized retained operator.  This is the local equation-(5.17)
regular factorization theorem. -/
theorem actualComplementOperatorSeries_eq_physicalRetainedOperator
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained) :
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          pairOperators retained)
        boundary.actualComplementPointwiseSummable =
      boundary.physicalRetainedOperator := by
  calc
    definition57LinearOperatorSeries
        (definition510Equation517PhysicalRegularComplementOperators
          pairOperators retained)
        boundary.actualComplementPointwiseSummable =
        definition57LinearOperatorSeries
          (fun fiber ↦
            (penroseBlock retained).comp (boundary.discardedBlock fiber))
          boundary.factorizedComplementPointwiseSummable := by
      apply LinearMap.ext
      intro f
      funext output
      apply tsum_congr
      intro fiber
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦ operator f output)
        (boundary.pairTermFactorization fiber)
    _ = boundary.physicalRetainedOperator :=
      boundary.factorizedComplementOperatorSeries_eq_physicalRetainedOperator

/-- Pointwise evaluation of the local factorization, in the form consumed by
the physical tail-fiber source reindexing. -/
theorem complementaryTsum_eq_physicalRetainedOperator
    (boundary : Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock
        retained)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (output : Definition51FullConfiguration d N) :
    (∑' fiber :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          retained,
      definition510Equation517PhysicalRegularComplementOperators
        pairOperators retained fiber f output) =
      boundary.physicalRetainedOperator f output := by
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦ operator f output)
    boundary.actualComplementOperatorSeries_eq_physicalRetainedOperator

end Definition510Equation517PhysicalRegularFactorizationBoundary

/-! ## A factorization family over all strict regular retained classes -/

/-- Local strict physical equation-(5.6) and pair-factorization data for every
regular retained class. -/
structure Definition510Equation517PhysicalRegularFactorizationFamilyBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N)) where
  atRetained : ∀ retained,
    Definition510Equation517PhysicalRegularFactorizationBoundary
      truncated time pairOperators pairPointwiseSummable penroseBlock retained

namespace Definition510Equation517PhysicalRegularFactorizationFamilyBoundary

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {pairOperators : Definition510Equation526PhysicalRegularPairClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {pairPointwiseSummable :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators}
  {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}

/-- The factorized retained operator family constructed from the local
boundaries. -/
def physicalRetainedOperators
    (boundary :
      Definition510Equation517PhysicalRegularFactorizationFamilyBoundary
        truncated time pairOperators pairPointwiseSummable penroseBlock) :
    Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun retained ↦ (boundary.atRetained retained).physicalRetainedOperator

/-- The factorized retained family is pointwise summable, inherited from the
genuinely summable strict regular pair family. -/
theorem physicalRetainedOperators_pointwiseSummable
    (boundary :
      Definition510Equation517PhysicalRegularFactorizationFamilyBoundary
        truncated time pairOperators pairPointwiseSummable penroseBlock) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalRetainedOperators := by
  intro f output
  have sigmaSummable :=
    definition510Equation517Physical_regularSigmaPointwiseSummable
      pairOperators pairPointwiseSummable f output
  have retainedSummable : Summable
      (fun retained ↦
        ∑' fiber :
            Definition510Equation517PhysicalRegularDiscardedComplementFiber
              retained,
          definition510Equation517PhysicalRegularComplementOperators
            pairOperators retained fiber f output) :=
    sigmaSummable.sigma
  apply retainedSummable.congr
  intro retained
  exact (boundary.atRetained retained).complementaryTsum_eq_physicalRetainedOperator
    f output

/-- The complete strict regular pair-operator series is exactly the series of
factorized retained Penrose/complement-flow operators. -/
theorem regularPairOperatorSeries_eq_physicalRetainedOperatorSeries
    (boundary :
      Definition510Equation517PhysicalRegularFactorizationFamilyBoundary
        truncated time pairOperators pairPointwiseSummable penroseBlock) :
    definition57LinearOperatorSeries pairOperators pairPointwiseSummable =
      definition57LinearOperatorSeries boundary.physicalRetainedOperators
        boundary.physicalRetainedOperators_pointwiseSummable := by
  apply LinearMap.ext
  intro f
  funext output
  calc
    definition57LinearOperatorSeries pairOperators pairPointwiseSummable
        f output =
        ∑' retained :
            Definition510Equation517PhysicalRegularRetainedClass
              N ell s parameters,
          ∑' fiber :
              Definition510Equation517PhysicalRegularDiscardedComplementFiber
                retained,
            definition510Equation517PhysicalRegularComplementOperators
              pairOperators retained fiber f output :=
      definition510Equation517Physical_regularPairOperatorSeries_eq_sigma
        pairOperators pairPointwiseSummable f output
    _ = ∑' retained,
          boundary.physicalRetainedOperators retained f output := by
      apply tsum_congr
      intro retained
      exact
        (boundary.atRetained retained).complementaryTsum_eq_physicalRetainedOperator
          f output
    _ = definition57LinearOperatorSeries
        boundary.physicalRetainedOperators
        boundary.physicalRetainedOperators_pointwiseSummable f output :=
      rfl

end Definition510Equation517PhysicalRegularFactorizationFamilyBoundary

end

end Boltzmann.HardSphere
