module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ExtensionalRegularError

/-!
# Strict physical retained fibers toward equation (5.17)

The strict physical equation-(5.26) carrier is already a quotient by
independent all-label-preserving isomorphisms of the retained and discarded
molecules.  Consequently, a raw retained representative and a raw discarded
representative cannot be recovered canonically from a pair class.

This file performs the retained/discarded reindexing entirely at the quotient
level.  The retained coordinate is the all-label-preserving quotient of the
physical regular/error union with labels in `[1,N]`.  Its regular and error
branches retain the literal physical `F_Lambda` and `F_Lambda^err` predicates.
For either branch, the discarded-complement index above a retained class is
defined to be the actual fiber of the pair-class projection.  Thus it retains
exactly the quotient-level complementary information and introduces no choice
of raw finite identity names.

Every type is therefore canonically equivalent to the sigma type of the image
coordinate and its genuine fiber.  The corresponding pointwise summability
and iterated-`tsum` reindexings follow without an additional bijectivity
assumption.  No independent quotient of discarded representatives, no fiber
collapse identity, and no replacement of the exact error branch by a signed
Penrose error class is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The strict retained quotient -/

/-- Raw retained representatives relevant to equation (5.17).  Membership is
the untagged physical regular/error union, including the zero-initial-link
condition, together with the ambient physical-label bound. -/
abbrev Definition510Equation517PhysicalRetainedRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {M : LabeledMolecule //
    (Definition57PhysicalExactIsFRepresentative parameters ell s M ∨
      Definition57PhysicalExactIsFErrorRepresentative parameters ell s M) ∧
      M.labels.labelSet ⊆ Finset.Icc 1 N}

/-- All-label-preserving physical equivalence restricted to the retained
representatives used at equation (5.17). -/
abbrev definition510Equation517PhysicalRetainedRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  physicalRepresentativeSetoid
    (fun M ↦
      (Definition57PhysicalExactIsFRepresentative parameters ell s M ∨
        Definition57PhysicalExactIsFErrorRepresentative parameters ell s M) ∧
        M.labels.labelSet ⊆ Finset.Icc 1 N)

/-- The strict retained coordinate for equation (5.17), modulo renamings
which preserve every physical particle label. -/
abbrev Definition510Equation517PhysicalRetainedClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  Quotient
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters)

/-- Send a raw retained representative to its strict physical class. -/
def definition510Equation517PhysicalRetainedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClass N ell s parameters :=
  Quotient.mk _ retained

/-- Equality of canonical retained classes is exactly
all-label-preserving physical equivalence of their representatives. -/
theorem definition510Equation517PhysicalRetainedClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (first second : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition510Equation517PhysicalRetainedClass first =
        definition510Equation517PhysicalRetainedClass second ↔
      PhysicalLabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-- Forget the discarded component of a raw physical pair while retaining
the complete physical retained predicate and label bound. -/
def definition510Equation517PhysicalPairRetainedRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters :=
  ⟨pair.retained.1, ⟨pair.retained.2, pair.retainedLabels_subset⟩⟩

/-- Strict componentwise equivalence of raw pairs implies strict physical
equivalence of their retained projections. -/
theorem
    definition510Equation517PhysicalPairRetainedRepresentative_equivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters).r
        (definition510Equation517PhysicalPairRetainedRepresentative first)
        (definition510Equation517PhysicalPairRetainedRepresentative second) :=
  equivalent.1

/-- The canonical quotient-level projection from a strict physical pair
class to its retained physical class. -/
def definition510Equation517PhysicalPairClassToRetainedClass
    {N ell s : ℕ} {parameters : Definition57Parameters} :
    Definition510Equation526PhysicalPairClass N ell s parameters →
      Definition510Equation517PhysicalRetainedClass N ell s parameters :=
  Quotient.map
    definition510Equation517PhysicalPairRetainedRepresentative
    (fun _ _ equivalent ↦
      definition510Equation517PhysicalPairRetainedRepresentative_equivalent
        equivalent)

@[simp]
theorem definition510Equation517PhysicalPairClassToRetainedClass_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    definition510Equation517PhysicalPairClassToRetainedClass
        (definition510Equation526PhysicalPairClass pair) =
      definition510Equation517PhysicalRetainedClass
        (definition510Equation517PhysicalPairRetainedRepresentative pair) :=
  rfl

/-! ## Literal regular and error branches of the retained quotient -/

/-- Physical `F_Lambda` membership descended to the strict retained class. -/
def Definition510Equation517PhysicalRetainedClassIsRegular
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Prop :=
  Quotient.liftOn retainedClass
    (fun retained ↦ Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1)
    (by
      intro first second equivalent
      rcases equivalent with ⟨retainedIso⟩
      exact propext
        (retainedIso.physicalExactIsFRepresentative_iff
          parameters ell s).symm)

/-- Physical `F_Lambda^err` membership descended to the strict retained
class. -/
def Definition510Equation517PhysicalRetainedClassIsError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Prop :=
  Quotient.liftOn retainedClass
    (fun retained ↦ Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1)
    (by
      intro first second equivalent
      rcases equivalent with ⟨retainedIso⟩
      exact propext
        (retainedIso.physicalExactIsFErrorRepresentative_iff
          parameters ell s).symm)

@[simp]
theorem definition510Equation517PhysicalRetainedClassIsRegular_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClassIsRegular
        (definition510Equation517PhysicalRetainedClass retained) ↔
      Definition57PhysicalExactIsFRepresentative
        parameters ell s retained.1 :=
  Iff.rfl

@[simp]
theorem definition510Equation517PhysicalRetainedClassIsError_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClassIsError
        (definition510Equation517PhysicalRetainedClass retained) ↔
      Definition57PhysicalExactIsFErrorRepresentative
        parameters ell s retained.1 :=
  Iff.rfl

/-- Every strict retained class belongs to the literal regular/error union. -/
theorem definition510Equation517PhysicalRetainedClass_regular_or_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClassIsRegular retainedClass ∨
      Definition510Equation517PhysicalRetainedClassIsError retainedClass := by
  refine Quotient.inductionOn retainedClass ?_
  intro retained
  exact retained.2.1

/-- The literal physical regular and exact-error predicates remain disjoint
after passage to the strict retained quotient. -/
theorem
    definition510Equation517PhysicalRetainedClass_not_regular_and_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    ¬ (Definition510Equation517PhysicalRetainedClassIsRegular retainedClass ∧
      Definition510Equation517PhysicalRetainedClassIsError retainedClass) := by
  refine Quotient.inductionOn retainedClass ?_
  intro retained both
  exact definition57PhysicalExactIsFRepresentative_not_isFErrorRepresentative
    parameters ell s retained.1 both.1 both.2

/-- The strict physical regular retained index in the first retained sum. -/
abbrev Definition510Equation517PhysicalRegularRetainedClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters //
    Definition510Equation517PhysicalRetainedClassIsRegular retainedClass}

/-- The strict physical exact-error retained index in the second retained
sum.  This is the literal `F_Lambda^err` branch. -/
abbrev Definition510Equation517PhysicalErrorRetainedClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {retainedClass : Definition510Equation517PhysicalRetainedClass
      N ell s parameters //
    Definition510Equation517PhysicalRetainedClassIsError retainedClass}

/-- The retained projection preserves the regular branch predicate exactly. -/
theorem
    definition510Equation517PhysicalPairRetainedClass_isRegular_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClassIsRegular
        (definition510Equation517PhysicalPairClassToRetainedClass pairClass) ↔
      Definition510Equation526PhysicalPairClassIsRegular pairClass := by
  refine Quotient.inductionOn pairClass ?_
  intro pair
  rfl

/-- The retained projection preserves the exact error predicate exactly. -/
theorem definition510Equation517PhysicalPairRetainedClass_isError_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedClassIsError
        (definition510Equation517PhysicalPairClassToRetainedClass pairClass) ↔
      Definition510Equation526PhysicalPairClassIsError pairClass := by
  refine Quotient.inductionOn pairClass ?_
  intro pair
  rfl

/-- Retained-class projection restricted to the regular pair branch. -/
def definition510Equation517PhysicalRegularPairToRetainedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters) :
    Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters :=
  ⟨definition510Equation517PhysicalPairClassToRetainedClass pair.1,
    (definition510Equation517PhysicalPairRetainedClass_isRegular_iff
      pair.1).2 pair.2⟩

/-- Retained-class projection restricted to the exact error pair branch. -/
def definition510Equation517PhysicalErrorPairToRetainedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters) :
    Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters :=
  ⟨definition510Equation517PhysicalPairClassToRetainedClass pair.1,
    (definition510Equation517PhysicalPairRetainedClass_isError_iff
      pair.1).2 pair.2⟩

/-! ## Honest quotient-level complementary fibers -/

/-- The exact quotient-level discarded-complement fiber over one regular
retained class.  An element is a strict regular pair class whose retained
projection is the specified class; hence no representative is chosen. -/
abbrev Definition510Equation517PhysicalRegularDiscardedComplementFiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :=
  {pair : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters //
    definition510Equation517PhysicalRegularPairToRetainedClass pair =
      retained}

/-- The exact quotient-level discarded-complement fiber over one exact error
retained class. -/
abbrev Definition510Equation517PhysicalErrorDiscardedComplementFiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :=
  {pair : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters //
    definition510Equation517PhysicalErrorPairToRetainedClass pair =
      retained}

/-- A strict regular pair class is canonically its retained class together
with an element of the actual projection fiber. -/
def definition510Equation517PhysicalRegularPairFiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalRegularPairClass N ell s parameters ≃
      Σ retained : Definition510Equation517PhysicalRegularRetainedClass
          N ell s parameters,
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          retained where
  toFun pair :=
    ⟨definition510Equation517PhysicalRegularPairToRetainedClass pair,
      ⟨pair, rfl⟩⟩
  invFun fiber := fiber.2.1
  left_inv pair := rfl
  right_inv fiber := by
    rcases fiber with ⟨retained, ⟨pair, projected⟩⟩
    subst retained
    rfl

/-- A strict exact-error pair class is canonically its retained error class
together with an element of the actual projection fiber. -/
def definition510Equation517PhysicalErrorPairFiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalErrorPairClass N ell s parameters ≃
      Σ retained : Definition510Equation517PhysicalErrorRetainedClass
          N ell s parameters,
        Definition510Equation517PhysicalErrorDiscardedComplementFiber
          retained where
  toFun pair :=
    ⟨definition510Equation517PhysicalErrorPairToRetainedClass pair,
      ⟨pair, rfl⟩⟩
  invFun fiber := fiber.2.1
  left_inv pair := rfl
  right_inv fiber := by
    rcases fiber with ⟨retained, ⟨pair, projected⟩⟩
    subst retained
    rfl

/-! ## Complement families and justified sigma summability -/

/-- Restrict a strict regular pair-class operator family to the genuine
quotient fiber over one retained class. -/
def definition510Equation517PhysicalRegularComplementOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters → Definition57LinearOperator X)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained → Definition57LinearOperator X :=
  fun fiber ↦ pairOperators fiber.1

/-- Restrict a strict exact-error pair-class operator family to the genuine
quotient fiber over one retained error class. -/
def definition510Equation517PhysicalErrorComplementOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained → Definition57LinearOperator X :=
  fun fiber ↦ pairOperators fiber.1

/-- Pointwise summability of the regular sigma family, transported through
the canonical quotient-level pair-to-fiber equivalence. -/
theorem definition510Equation517Physical_regularSigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ retained : Definition510Equation517PhysicalRegularRetainedClass
            N ell s parameters,
          Definition510Equation517PhysicalRegularDiscardedComplementFiber
            retained ↦
        pairOperators
          ((definition510Equation517PhysicalRegularPairFiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact (definition510Equation517PhysicalRegularPairFiberEquiv
    N ell s parameters).symm.summable_iff.mpr
      (pairPointwiseSummable f z)

/-- Pointwise summability of the exact-error sigma family, transported
through its canonical quotient-level pair-to-fiber equivalence. -/
theorem definition510Equation517Physical_errorSigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ retained : Definition510Equation517PhysicalErrorRetainedClass
            N ell s parameters,
          Definition510Equation517PhysicalErrorDiscardedComplementFiber
            retained ↦
        pairOperators
          ((definition510Equation517PhysicalErrorPairFiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact (definition510Equation517PhysicalErrorPairFiberEquiv
    N ell s parameters).symm.summable_iff.mpr
      (pairPointwiseSummable f z)

/-- Every regular quotient-level complement fiber is pointwise summable.
This is a consequence of sigma summability, not a separate premise. -/
theorem definition510Equation517Physical_regularComplementPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalRegularComplementOperators
        pairOperators retained) := by
  intro f z
  exact (definition510Equation517Physical_regularSigmaPointwiseSummable
    pairOperators pairPointwiseSummable f z).sigma_factor retained

/-- Every exact-error quotient-level complement fiber is pointwise
summable, derived from the transported sigma family. -/
theorem definition510Equation517Physical_errorComplementPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalErrorComplementOperators
        pairOperators retained) := by
  intro f z
  exact (definition510Equation517Physical_errorSigmaPointwiseSummable
    pairOperators pairPointwiseSummable f z).sigma_factor retained

/-! ## Exact pointwise `tsum` reindexing -/

/-- Exact pointwise reindexing of a convergent strict regular pair-class
operator series as an iterated sum over retained classes and their genuine
quotient fibers. -/
theorem definition510Equation517Physical_regularPairOperatorSeries_eq_sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
      ∑' retained : Definition510Equation517PhysicalRegularRetainedClass
          N ell s parameters,
        ∑' fiber :
            Definition510Equation517PhysicalRegularDiscardedComplementFiber
              retained,
          definition510Equation517PhysicalRegularComplementOperators
            pairOperators retained fiber f z := by
  let reindex := definition510Equation517PhysicalRegularPairFiberEquiv
    N ell s parameters
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' pair, pairOperators pair f z := rfl
    _ = ∑' fiber, pairOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq (fun pair ↦ pairOperators pair f z)).symm
    _ = ∑' retained,
          ∑' fiber,
            pairOperators (reindex.symm ⟨retained, fiber⟩) f z :=
      (definition510Equation517Physical_regularSigmaPointwiseSummable
        pairOperators pairPointwiseSummable f z).tsum_sigma
    _ = ∑' retained,
          ∑' fiber,
            definition510Equation517PhysicalRegularComplementOperators
              pairOperators retained fiber f z := by
      rfl

/-- Exact pointwise reindexing of a convergent strict exact-error pair-class
operator series as an iterated sum over exact-error retained classes and
their genuine quotient fibers. -/
theorem definition510Equation517Physical_errorPairOperatorSeries_eq_sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
      ∑' retained : Definition510Equation517PhysicalErrorRetainedClass
          N ell s parameters,
        ∑' fiber :
            Definition510Equation517PhysicalErrorDiscardedComplementFiber
              retained,
          definition510Equation517PhysicalErrorComplementOperators
            pairOperators retained fiber f z := by
  let reindex := definition510Equation517PhysicalErrorPairFiberEquiv
    N ell s parameters
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' pair, pairOperators pair f z := rfl
    _ = ∑' fiber, pairOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq (fun pair ↦ pairOperators pair f z)).symm
    _ = ∑' retained,
          ∑' fiber,
            pairOperators (reindex.symm ⟨retained, fiber⟩) f z :=
      (definition510Equation517Physical_errorSigmaPointwiseSummable
        pairOperators pairPointwiseSummable f z).tsum_sigma
    _ = ∑' retained,
          ∑' fiber,
            definition510Equation517PhysicalErrorComplementOperators
              pairOperators retained fiber f z := by
      rfl

end

end Boltzmann.HardSphere
