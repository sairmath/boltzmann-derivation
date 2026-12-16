module

public import Boltzmann.HardSphere.ExactPenroseEquation517Series
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525526Sums

/-!
# Physical strict-class operator reindexing toward equation (5.17)

The generic equation-(5.17) operator algebra previously used the older
literal equation-(5.25)/(5.26) carriers.  This file migrates its first
reindexing step to the corrected strict physical quotient carriers.

Raw source, created-target, and retained/discarded-pair operator families
must be invariant under their exact quotient relations before they descend.
The two paper reindexing steps also have separate compatibility predicates:
source operators agree after forgetting source-presentation data, and created
and pair operators agree on every certified physical split.

Conditional on the two still-uninhabited physical bijection boundaries and
pointwise summability of the source family, the descended operator series are
equal.  No concrete Definition-5.7 operator family, regular/error split, or
Definition-3.3 non-root-label averaging is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Invariant raw operator families -/

/-- A raw source operator family is invariant under the complete strict
source-presentation relation. -/
def Definition510Equation525PhysicalSourceOperatorInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ first second,
    Definition510Equation525PhysicalSourceEquivalent first second →
      operators first = operators second

/-- A raw created-target operator family is invariant under complete
all-label-preserving physical molecule isomorphism. -/
def Definition510Equation525PhysicalCreatedOperatorInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ first second,
    PhysicalLabeledMoleculeEquivalent first.1 second.1 →
      operators first = operators second

/-- A raw equation-(5.26) pair operator family is invariant under the exact
componentwise strict physical pair relation. -/
def Definition510Equation526PhysicalPairOperatorInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (operators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X) : Prop :=
  ∀ first second,
    Definition510Equation526PhysicalPairEquivalent first second →
      operators first = operators second

/-- Descend an invariant source operator family to strict source classes. -/
def definition510Equation525PhysicalSourceClassOperator
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant : Definition510Equation525PhysicalSourceOperatorInvariant
      operators) :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X :=
  fun sourceClass ↦ Quotient.liftOn sourceClass operators invariant

/-- Descend an invariant created-target operator family to strict created
classes. -/
def definition510Equation525PhysicalCreatedClassOperator
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant : Definition510Equation525PhysicalCreatedOperatorInvariant
      operators) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N → Definition57LinearOperator X :=
  fun createdClass ↦ Quotient.liftOn createdClass operators invariant

/-- Descend an invariant pair operator family to strict pair classes. -/
def definition510Equation526PhysicalPairClassOperator
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (operators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X)
    (invariant : Definition510Equation526PhysicalPairOperatorInvariant
      operators) :
    Definition510Equation526PhysicalPairClass
        N ell s parameters → Definition57LinearOperator X :=
  fun pairClass ↦ Quotient.liftOn pairClass operators invariant

@[simp]
theorem definition510Equation525PhysicalSourceClassOperator_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant : Definition510Equation525PhysicalSourceOperatorInvariant
      operators)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceClassOperator operators invariant
        (definition510Equation525PhysicalSourceClass source) =
      operators source :=
  rfl

@[simp]
theorem definition510Equation525PhysicalCreatedClassOperator_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (operators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (invariant : Definition510Equation525PhysicalCreatedOperatorInvariant
      operators)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalCreatedClassOperator operators invariant
        (definition510Equation525PhysicalCreatedClass target) =
      operators target :=
  rfl

@[simp]
theorem definition510Equation526PhysicalPairClassOperator_mk
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (operators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X)
    (invariant : Definition510Equation526PhysicalPairOperatorInvariant
      operators)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    definition510Equation526PhysicalPairClassOperator operators invariant
        (definition510Equation526PhysicalPairClass pair) = operators pair :=
  rfl

/-! ## Exact operator compatibility -/

/-- Source and created class operators agree after forgetting the complete
source-presentation data. -/
def Definition510Equation525PhysicalClassOperatorCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (sourceOperators : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ sourceClass,
    sourceOperators sourceClass =
      createdOperators
        (definition510Equation525PhysicalForgetSourceClass sourceClass)

/-- Created and pair class operators agree on every certified physical
split. -/
def Definition510Equation526PhysicalSplitClassOperatorCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    createdOperators
        (definition510Equation526PhysicalSplitCreatedProjection split) =
      pairOperators
        (definition510Equation526PhysicalSplitPairProjection split)

/-- Representative-level source/created operator compatibility. -/
def Definition510Equation525PhysicalRawOperatorCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (sourceOperators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X) : Prop :=
  ∀ source,
    sourceOperators source =
      createdOperators (definition510Equation525PhysicalForget source)

/-- Representative-level created/pair operator compatibility on every
certified physical split. -/
def Definition510Equation526PhysicalSplitRawOperatorCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    createdOperators (definition510Equation525PhysicalForget split.source) =
      pairOperators split.physicalEquation526Pair

/-- Raw source/created operator compatibility descends to strict quotient
classes. -/
theorem definition510Equation525PhysicalClassOperator_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (sourceOperators : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (sourceInvariant :
      Definition510Equation525PhysicalSourceOperatorInvariant sourceOperators)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedOperatorInvariant
        createdOperators)
    (compatible : Definition510Equation525PhysicalRawOperatorCompatibility
      sourceOperators createdOperators) :
    Definition510Equation525PhysicalClassOperatorCompatibility
      (definition510Equation525PhysicalSourceClassOperator
        sourceOperators sourceInvariant)
      (definition510Equation525PhysicalCreatedClassOperator
        createdOperators createdInvariant) := by
  intro sourceClass
  refine Quotient.inductionOn sourceClass ?_
  intro source
  exact compatible source

/-- Raw created/pair operator compatibility descends to every strict
quotient-level split. -/
theorem definition510Equation526PhysicalSplitClassOperator_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (createdOperators : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → Definition57LinearOperator X)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedOperatorInvariant
        createdOperators)
    (pairInvariant :
      Definition510Equation526PhysicalPairOperatorInvariant pairOperators)
    (compatible : Definition510Equation526PhysicalSplitRawOperatorCompatibility
      createdOperators pairOperators) :
    Definition510Equation526PhysicalSplitClassOperatorCompatibility
      (definition510Equation525PhysicalCreatedClassOperator
        createdOperators createdInvariant)
      (definition510Equation526PhysicalPairClassOperator
        pairOperators pairInvariant) := by
  intro split
  exact compatible split

/-! ## Conditional physical operator-series reindexing -/

/-- The two compatibility statements combine into equality of corresponding
operators along the composite strict physical equivalence. -/
theorem definition510Equation517PhysicalOperator_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    sourceOperators sourceClass =
      pairOperators
        (definition510Equation525526PhysicalEquiv
          equation525 equation526 sourceClass) := by
  rw [definition510Equation525526PhysicalEquiv_apply]
  calc
    sourceOperators sourceClass =
        createdOperators
          (definition510Equation525PhysicalForgetSourceClass sourceClass) :=
      equation525Compatible sourceClass
    _ = pairOperators
        (equation526.equiv
          (definition510Equation525PhysicalForgetSourceClass sourceClass)) := by
      let createdClass :=
        definition510Equation525PhysicalForgetSourceClass sourceClass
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

/-- Pointwise summability transports from strict physical source classes to
strict physical printed pair classes. -/
theorem definition510Equation517Physical_pairPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators := by
  intro f z
  let reindex :=
    definition510Equation525526PhysicalEquiv equation525 equation526
  have compatible : ∀ sourceClass,
      sourceOperators sourceClass f z =
        pairOperators (reindex sourceClass) f z := by
    intro sourceClass
    exact congrArg
      (fun operator : Definition57LinearOperator X ↦ operator f z)
      (definition510Equation517PhysicalOperator_compatible
        equation525 equation526 sourceOperators createdOperators pairOperators
        equation525Compatible equation526Compatible sourceClass)
  have composedSummable :
      Summable (fun sourceClass ↦ pairOperators (reindex sourceClass) f z) :=
    (sourceSummable f z).congr compatible
  exact reindex.summable_iff.mp composedSummable

/-- Exact equality of the strict physical source-class and printed-pair-class
operator series, conditional on both bijection boundaries, both operator
compatibilities, and pointwise source summability. -/
theorem definition510Equation517Physical_reindexedOperatorSeries
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    definition57LinearOperatorSeries sourceOperators sourceSummable =
      definition57LinearOperatorSeries pairOperators
        (definition510Equation517Physical_pairPointwiseSummable
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  let reindex :=
    definition510Equation525526PhysicalEquiv equation525 equation526
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable f z =
        ∑' sourceClass, sourceOperators sourceClass f z := rfl
    _ = ∑' sourceClass,
        pairOperators (reindex sourceClass) f z := by
      apply tsum_congr
      intro sourceClass
      exact congrArg
        (fun operator : Definition57LinearOperator X ↦ operator f z)
        (definition510Equation517PhysicalOperator_compatible
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceClass)
    _ = ∑' pairClass, pairOperators pairClass f z :=
      reindex.tsum_eq (fun pairClass ↦ pairOperators pairClass f z)
    _ = definition57LinearOperatorSeries pairOperators
        (definition510Equation517Physical_pairPointwiseSummable
          equation525 equation526 sourceOperators createdOperators pairOperators
          equation525Compatible equation526Compatible sourceSummable) f z :=
      rfl

/-- Representative-invariant raw operator families instantiate the corrected
strict physical operator-series reindexing. -/
theorem definition510Equation517PhysicalRaw_reindexedOperatorSeries
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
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
      Definition510Equation525PhysicalSourceOperatorInvariant sourceOperators)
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
      (definition510Equation525PhysicalSourceClassOperator
        sourceOperators sourceInvariant)) :
    definition57LinearOperatorSeries
        (definition510Equation525PhysicalSourceClassOperator
          sourceOperators sourceInvariant) sourceSummable =
      definition57LinearOperatorSeries
        (definition510Equation526PhysicalPairClassOperator
          pairOperators pairInvariant)
        (definition510Equation517Physical_pairPointwiseSummable
          equation525 equation526
          (definition510Equation525PhysicalSourceClassOperator
            sourceOperators sourceInvariant)
          (definition510Equation525PhysicalCreatedClassOperator
            createdOperators createdInvariant)
          (definition510Equation526PhysicalPairClassOperator
            pairOperators pairInvariant)
          (definition510Equation525PhysicalClassOperator_compatible
            sourceOperators createdOperators sourceInvariant createdInvariant
              equation525Compatible)
          (definition510Equation526PhysicalSplitClassOperator_compatible
            createdOperators pairOperators createdInvariant pairInvariant
              equation526Compatible)
          sourceSummable) :=
  definition510Equation517Physical_reindexedOperatorSeries
    equation525 equation526
    (definition510Equation525PhysicalSourceClassOperator
      sourceOperators sourceInvariant)
    (definition510Equation525PhysicalCreatedClassOperator
      createdOperators createdInvariant)
    (definition510Equation526PhysicalPairClassOperator
      pairOperators pairInvariant)
    (definition510Equation525PhysicalClassOperator_compatible
      sourceOperators createdOperators sourceInvariant createdInvariant
        equation525Compatible)
    (definition510Equation526PhysicalSplitClassOperator_compatible
      createdOperators pairOperators createdInvariant pairInvariant
        equation526Compatible)
    sourceSummable

end

end Boltzmann.HardSphere
