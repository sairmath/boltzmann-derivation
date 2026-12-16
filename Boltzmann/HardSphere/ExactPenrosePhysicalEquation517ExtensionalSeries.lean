module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517Series
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525526ExtensionalSums

/-!
# Paper-facing physical operator reindexing toward equation (5.17)

This module migrates the source-to-pair linear-operator series from the
auxiliary trace-transport source quotient to the paper-facing structural
equation-(5.25) quotient.  Raw source operators need only be invariant under
the printed base/target/overlap/order/forest relation; they do not have to
transport hidden creation-witness spaces.

The created and pair operator descents, equation-(5.26) split compatibility,
and both still-uninhabited bijection boundaries remain unchanged.  Concrete
Definition-5.7 operator terms and the later Definition-3.3 averaging are not
constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- A raw source operator family invariant under the paper-facing structural
equation-(5.25) relation. -/
def Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ first second,
    Definition510Equation525PhysicalExtensionalSourceEquivalent first second →
      operators first = operators second

/-- Descend an invariant source operator family to paper-facing structural
source classes. -/
def definition510Equation525PhysicalExtensionalSourceClassOperator
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant :
      Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
        operators) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X :=
  fun sourceClass ↦ Quotient.liftOn sourceClass operators invariant

@[simp]
theorem definition510Equation525PhysicalExtensionalSourceClassOperator_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant :
      Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
        operators)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalExtensionalSourceClassOperator
        operators invariant
        (definition510Equation525PhysicalExtensionalSourceClass source) =
      operators source :=
  rfl

/-- Paper-facing source-class operators agree with created-class operators
after forgetting the printed source data. -/
def Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (sourceOperators :
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ sourceClass,
    sourceOperators sourceClass =
      createdOperators
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass)

/-- Raw source/created operator compatibility descends to the paper-facing
structural source quotient. -/
theorem definition510Equation525PhysicalExtensionalClassOperator_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (sourceOperators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (sourceInvariant :
      Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
        sourceOperators)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedOperatorInvariant
        createdOperators)
    (compatible : Definition510Equation525PhysicalRawOperatorCompatibility
      sourceOperators createdOperators) :
    Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
      (definition510Equation525PhysicalExtensionalSourceClassOperator
        sourceOperators sourceInvariant)
      (definition510Equation525PhysicalCreatedClassOperator
        createdOperators createdInvariant) := by
  intro sourceClass
  refine Quotient.inductionOn sourceClass ?_
  intro source
  exact compatible source

/-- Two-step operator compatibility along the paper-facing structural
source-to-pair equivalence. -/
theorem definition510Equation517PhysicalExtensionalOperator_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators :
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) :
    sourceOperators sourceClass =
      pairOperators
        (definition510Equation525526PhysicalExtensionalEquiv
          equation525 equation526 sourceClass) := by
  rw [definition510Equation525526PhysicalExtensionalEquiv_apply]
  calc
    sourceOperators sourceClass =
        createdOperators
          (definition510Equation525PhysicalForgetExtensionalSourceClass
            sourceClass) :=
      equation525Compatible sourceClass
    _ = pairOperators
        (equation526.equiv
          (definition510Equation525PhysicalForgetExtensionalSourceClass
            sourceClass)) := by
      let createdClass :=
        definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass
      rcases equation526.created_surjective createdClass with
        ⟨split, splitCreated_eq⟩
      calc
        createdOperators createdClass =
            createdOperators
              (definition510Equation526PhysicalSplitCreatedProjection split) :=
          congrArg createdOperators splitCreated_eq.symm
        _ = pairOperators
            (definition510Equation526PhysicalSplitPairProjection split) :=
          equation526Compatible split
        _ = pairOperators (equation526.equiv createdClass) := by
          rw [← equation526.equiv_split split, splitCreated_eq]

/-- Pointwise summability transports from paper-facing structural source
classes to strict physical printed pair classes. -/
theorem definition510Equation517PhysicalExtensional_pairPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators :
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators := by
  intro f z
  let reindex :=
    definition510Equation525526PhysicalExtensionalEquiv
      equation525 equation526
  have compatible : ∀ sourceClass,
      sourceOperators sourceClass f z =
        pairOperators (reindex sourceClass) f z := by
    intro sourceClass
    exact congrArg
      (fun operator : Definition57LinearOperator X ↦ operator f z)
      (definition510Equation517PhysicalExtensionalOperator_compatible
        equation525 equation526 sourceOperators createdOperators pairOperators
        equation525Compatible equation526Compatible sourceClass)
  have composedSummable :
      Summable (fun sourceClass ↦ pairOperators (reindex sourceClass) f z) :=
    (sourceSummable f z).congr compatible
  exact reindex.summable_iff.mp composedSummable

/-- Equality of the paper-facing structural source-class and strict physical
pair-class operator series. -/
theorem definition510Equation517PhysicalExtensional_reindexedOperatorSeries
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators :
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    definition57LinearOperatorSeries sourceOperators sourceSummable =
      definition57LinearOperatorSeries pairOperators
        (definition510Equation517PhysicalExtensional_pairPointwiseSummable
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  let reindex :=
    definition510Equation525526PhysicalExtensionalEquiv
      equation525 equation526
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable f z =
        ∑' sourceClass, sourceOperators sourceClass f z := rfl
    _ = ∑' sourceClass,
        pairOperators (reindex sourceClass) f z := by
      apply tsum_congr
      intro sourceClass
      exact congrArg
        (fun operator : Definition57LinearOperator X ↦ operator f z)
        (definition510Equation517PhysicalExtensionalOperator_compatible
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceClass)
    _ = ∑' pairClass, pairOperators pairClass f z :=
      reindex.tsum_eq (fun pairClass ↦ pairOperators pairClass f z)
    _ = definition57LinearOperatorSeries pairOperators
        (definition510Equation517PhysicalExtensional_pairPointwiseSummable
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceSummable) f z :=
      rfl

/-- Representative-invariant raw operators instantiate the paper-facing
structural source-to-pair series identity. -/
theorem
    definition510Equation517PhysicalExtensionalRaw_reindexedOperatorSeries
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X)
    (sourceInvariant :
      Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
        sourceOperators)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedOperatorInvariant
        createdOperators)
    (pairInvariant :
      Definition510Equation526PhysicalPairOperatorInvariant pairOperators)
    (equation525Compatible :
      Definition510Equation525PhysicalRawOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitRawOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable : Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation525PhysicalExtensionalSourceClassOperator
        sourceOperators sourceInvariant)) :
    definition57LinearOperatorSeries
        (definition510Equation525PhysicalExtensionalSourceClassOperator
          sourceOperators sourceInvariant) sourceSummable =
      definition57LinearOperatorSeries
        (definition510Equation526PhysicalPairClassOperator
          pairOperators pairInvariant)
        (definition510Equation517PhysicalExtensional_pairPointwiseSummable
          equation525 equation526
          (definition510Equation525PhysicalExtensionalSourceClassOperator
            sourceOperators sourceInvariant)
          (definition510Equation525PhysicalCreatedClassOperator
            createdOperators createdInvariant)
          (definition510Equation526PhysicalPairClassOperator
            pairOperators pairInvariant)
          (definition510Equation525PhysicalExtensionalClassOperator_compatible
            sourceOperators createdOperators sourceInvariant createdInvariant
              equation525Compatible)
          (definition510Equation526PhysicalSplitClassOperator_compatible
            createdOperators pairOperators createdInvariant pairInvariant
              equation526Compatible)
          sourceSummable) :=
  definition510Equation517PhysicalExtensional_reindexedOperatorSeries
    equation525 equation526
    (definition510Equation525PhysicalExtensionalSourceClassOperator
      sourceOperators sourceInvariant)
    (definition510Equation525PhysicalCreatedClassOperator
      createdOperators createdInvariant)
    (definition510Equation526PhysicalPairClassOperator
      pairOperators pairInvariant)
    (definition510Equation525PhysicalExtensionalClassOperator_compatible
      sourceOperators createdOperators sourceInvariant createdInvariant
        equation525Compatible)
    (definition510Equation526PhysicalSplitClassOperator_compatible
      createdOperators pairOperators createdInvariant pairInvariant
        equation526Compatible)
    sourceSummable

end

end Boltzmann.HardSphere
