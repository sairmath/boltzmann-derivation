module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Definition511Bridge

/-!
# Strict retained fibers over Definition 5.11 toward equation (5.37)

The strict physical retained quotient used in the equation-(5.17)
reindexing preserves every particle label.  Definition 5.11 uses the coarser
Definition-3.3 equivalence relation, which preserves only the distinguished
root labels.  This file constructs the resulting canonical one-way maps from
the regular and exact-error strict retained branches to their corresponding
Definition-5.11 classes.

The already constructed maps from strict physical pair classes to Definition
5.11 factor through these retained-class projections.  Above either
Definition-5.11 class, the remaining strict retained information is recorded
by the literal projection fiber.  This gives canonical sigma decompositions
and exact pointwise `tsum` reindexings without an injectivity or surjectivity
claim about either projection.

No identification with label subsets or molecule orbits, no label-placement
cardinality, and no subset-term constancy is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Raw regular and error branches of the strict retained quotient -/

/-- Raw strict physical retained representatives in the regular branch. -/
abbrev Definition510Equation517PhysicalRegularRetainedRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters //
    Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1}

/-- Raw strict physical retained representatives in the exact-error branch. -/
abbrev Definition510Equation517PhysicalErrorRetainedRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters //
    Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1}

/-- The all-label-preserving relation restricted to raw regular retained
representatives. -/
def definition510Equation517PhysicalRegularRetainedRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Setoid (Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters) :=
  Setoid.comap Subtype.val
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters)

/-- The all-label-preserving relation restricted to raw exact-error retained
representatives. -/
def definition510Equation517PhysicalErrorRetainedRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Setoid (Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) :=
  Setoid.comap Subtype.val
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters)

/-- The regular branch subtype of the strict retained quotient is canonically
the quotient of raw regular retained representatives. -/
def definition510Equation517PhysicalRegularRetainedClassRepresentativeEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters ≃
      Quotient
        (definition510Equation517PhysicalRegularRetainedRepresentativeSetoid
          N ell s parameters) :=
  @Equiv.subtypeQuotientEquivQuotientSubtype
    (Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (fun retained ↦ Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1)
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters)
    (definition510Equation517PhysicalRegularRetainedRepresentativeSetoid
      N ell s parameters)
    Definition510Equation517PhysicalRetainedClassIsRegular
    (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl)

/-- The exact-error branch subtype of the strict retained quotient is
canonically the quotient of raw exact-error retained representatives. -/
def definition510Equation517PhysicalErrorRetainedClassRepresentativeEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters ≃
      Quotient
        (definition510Equation517PhysicalErrorRetainedRepresentativeSetoid
          N ell s parameters) :=
  @Equiv.subtypeQuotientEquivQuotientSubtype
    (Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (fun retained ↦ Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1)
    (definition510Equation517PhysicalRetainedRepresentativeSetoid
      N ell s parameters)
    (definition510Equation517PhysicalErrorRetainedRepresentativeSetoid
      N ell s parameters)
    Definition510Equation517PhysicalRetainedClassIsError
    (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl)

/-! ## Forgetful maps to Definition-5.11 representatives -/

/-- Forget the physical certificate and strict label placement of a raw
regular retained representative. -/
def definition510Equation517PhysicalRegularRetainedToExactF
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters) :
    Definition57ExactF parameters ell s :=
  ⟨retained.1.1, retained.2.1⟩

/-- Forget the physical certificate and strict label placement of a raw
exact-error retained representative. -/
def definition510Equation517PhysicalErrorRetainedToExactFError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) :
    Definition57ExactFError parameters ell s :=
  ⟨retained.1.1, retained.2.1⟩

@[simp]
theorem definition510Equation517PhysicalRegularRetainedToExactF_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters) :
    (definition510Equation517PhysicalRegularRetainedToExactF retained).1 =
      retained.1.1 :=
  rfl

@[simp]
theorem definition510Equation517PhysicalErrorRetainedToExactFError_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters) :
    (definition510Equation517PhysicalErrorRetainedToExactFError retained).1 =
      retained.1.1 :=
  rfl

/-- All-label-preserving equivalence of raw regular retained
representatives implies Definition-3.3 equivalence after forgetting the
extra label information. -/
theorem
    definition510Equation517PhysicalRegularRetainedToExactF_equivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second :
      Definition510Equation517PhysicalRegularRetainedRepresentative
        N ell s parameters}
    (equivalent :
      (definition510Equation517PhysicalRegularRetainedRepresentativeSetoid
        N ell s parameters).r first second) :
    LabeledMoleculeEquivalent
      (definition510Equation517PhysicalRegularRetainedToExactF first).1
      (definition510Equation517PhysicalRegularRetainedToExactF second).1 :=
  physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    equivalent

/-- All-label-preserving equivalence of raw exact-error retained
representatives implies Definition-3.3 equivalence after forgetting the
extra label information. -/
theorem
    definition510Equation517PhysicalErrorRetainedToExactFError_equivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second :
      Definition510Equation517PhysicalErrorRetainedRepresentative
        N ell s parameters}
    (equivalent :
      (definition510Equation517PhysicalErrorRetainedRepresentativeSetoid
        N ell s parameters).r first second) :
    LabeledMoleculeEquivalent
      (definition510Equation517PhysicalErrorRetainedToExactFError first).1
      (definition510Equation517PhysicalErrorRetainedToExactFError second).1 :=
  physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    equivalent

/-! ## Canonical projections to Definition 5.11 -/

/-- Canonically forget all-label preservation on one strict physical regular
retained class. -/
def definition510Equation517PhysicalRegularRetainedClassToDefinition511F
    {N ell s : ℕ} {parameters : Definition57Parameters} :
    Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters →
      Definition511F parameters ell s :=
  Quotient.map
      definition510Equation517PhysicalRegularRetainedToExactF
      (fun _ _ equivalent ↦
        definition510Equation517PhysicalRegularRetainedToExactF_equivalent
          equivalent) ∘
    definition510Equation517PhysicalRegularRetainedClassRepresentativeEquiv
      N ell s parameters

/-- Canonically forget all-label preservation on one strict physical
exact-error retained class. -/
def
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
    {N ell s : ℕ} {parameters : Definition57Parameters} :
    Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters →
      Definition511FError parameters ell s :=
  Quotient.map
      definition510Equation517PhysicalErrorRetainedToExactFError
      (fun _ _ equivalent ↦
        definition510Equation517PhysicalErrorRetainedToExactFError_equivalent
          equivalent) ∘
    definition510Equation517PhysicalErrorRetainedClassRepresentativeEquiv
      N ell s parameters

/-- Representative computation for the regular retained-class projection. -/
@[simp]
theorem
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1) :
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        ⟨definition510Equation517PhysicalRetainedClass retained, regular⟩ =
      definition511FClass parameters ell s
        ⟨retained.1, regular.1⟩ :=
  rfl

/-- Representative computation for the exact-error retained-class
projection. -/
@[simp]
theorem
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1) :
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        ⟨definition510Equation517PhysicalRetainedClass retained, error⟩ =
      definition511FErrorClass parameters ell s
        ⟨retained.1, error.1⟩ :=
  rfl

/-! ## Factorization of the strict pair projections -/

/-- The existing strict regular pair-to-Definition-5.11 map factors through
the strict retained-class projection. -/
theorem
    definition510Equation526PhysicalRegularPairClassToDefinition511F_factor
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters) :
    definition510Equation526PhysicalRegularPairClassToDefinition511F pair =
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        (definition510Equation517PhysicalRegularPairToRetainedClass pair) := by
  let branchEquiv :=
    definition510Equation526PhysicalRegularPairClassRepresentativeEquiv
      N ell s parameters
  have representative_identity :
      ∀ quotientRepresentative,
        definition510Equation526PhysicalRegularPairClassToDefinition511F
            (branchEquiv.symm quotientRepresentative) =
          definition510Equation517PhysicalRegularRetainedClassToDefinition511F
            (definition510Equation517PhysicalRegularPairToRetainedClass
              (branchEquiv.symm quotientRepresentative)) := by
    intro quotientRepresentative
    refine Quotient.inductionOn quotientRepresentative ?_
    intro representative
    rfl
  simpa [branchEquiv] using representative_identity (branchEquiv pair)

/-- The existing strict exact-error pair-to-Definition-5.11 map factors
through the strict retained-class projection. -/
theorem
    definition510Equation526PhysicalErrorPairClassToDefinition511FError_factor
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters) :
    definition510Equation526PhysicalErrorPairClassToDefinition511FError pair =
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        (definition510Equation517PhysicalErrorPairToRetainedClass pair) := by
  let branchEquiv :=
    definition510Equation526PhysicalErrorPairClassRepresentativeEquiv
      N ell s parameters
  have representative_identity :
      ∀ quotientRepresentative,
        definition510Equation526PhysicalErrorPairClassToDefinition511FError
            (branchEquiv.symm quotientRepresentative) =
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            (definition510Equation517PhysicalErrorPairToRetainedClass
              (branchEquiv.symm quotientRepresentative)) := by
    intro quotientRepresentative
    refine Quotient.inductionOn quotientRepresentative ?_
    intro representative
    rfl
  simpa [branchEquiv] using representative_identity (branchEquiv pair)

/-! ## Honest strict-retained fibers over Definition 5.11 -/

/-- The genuine fiber of the regular strict-retained projection over one
Definition-5.11 regular class. -/
abbrev Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (definition511Class : Definition511F parameters ell s) :=
  {retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters //
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        retained = definition511Class}

/-- The genuine fiber of the exact-error strict-retained projection over one
Definition-5.11 error class. -/
abbrev Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (definition511Class : Definition511FError parameters ell s) :=
  {retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters //
    definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        retained = definition511Class}

/-- A strict regular retained class is canonically its Definition-5.11 image
together with its location in the actual projection fiber. -/
def definition510Equation517PhysicalRegularRetainedDefinition511FiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters ≃
      Σ definition511Class : Definition511F parameters ell s,
        Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
          (N := N) definition511Class where
  toFun retained :=
    ⟨definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        retained,
      ⟨retained, rfl⟩⟩
  invFun fiber := fiber.2.1
  left_inv retained := rfl
  right_inv fiber := by
    rcases fiber with ⟨definition511Class, ⟨retained, projected⟩⟩
    subst definition511Class
    rfl

/-- A strict exact-error retained class is canonically its Definition-5.11
error image together with its location in the actual projection fiber. -/
def definition510Equation517PhysicalErrorRetainedDefinition511FiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters ≃
      Σ definition511Class : Definition511FError parameters ell s,
        Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
          (N := N) definition511Class where
  toFun retained :=
    ⟨definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        retained,
      ⟨retained, rfl⟩⟩
  invFun fiber := fiber.2.1
  left_inv retained := rfl
  right_inv fiber := by
    rcases fiber with ⟨definition511Class, ⟨retained, projected⟩⟩
    subst definition511Class
    rfl

/-! ## Fiber operator families and summability -/

/-- Restrict a regular strict-retained operator family to one genuine fiber
over Definition 5.11. -/
def definition510Equation517PhysicalRegularRetainedDefinition511FiberOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (definition511Class : Definition511F parameters ell s) :
    Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := N) definition511Class → Definition57LinearOperator X :=
  fun fiber ↦ retainedOperators fiber.1

/-- Restrict an exact-error strict-retained operator family to one genuine
fiber over Definition 5.11. -/
def definition510Equation517PhysicalErrorRetainedDefinition511FiberOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (definition511Class : Definition511FError parameters ell s) :
    Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := N) definition511Class → Definition57LinearOperator X :=
  fun fiber ↦ retainedOperators fiber.1

/-- Pointwise summability of a regular strict-retained family transported to
its Definition-5.11 sigma decomposition. -/
theorem
    definition510Equation517Physical_regularRetainedDefinition511SigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ definition511Class : Definition511F parameters ell s,
          Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
            (N := N) definition511Class ↦
        retainedOperators
          ((definition510Equation517PhysicalRegularRetainedDefinition511FiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact
    (definition510Equation517PhysicalRegularRetainedDefinition511FiberEquiv
      N ell s parameters).symm.summable_iff.mpr
        (retainedPointwiseSummable f z)

/-- Pointwise summability of an exact-error strict-retained family
transported to its Definition-5.11 sigma decomposition. -/
theorem
    definition510Equation517Physical_errorRetainedDefinition511SigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ definition511Class : Definition511FError parameters ell s,
          Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
            (N := N) definition511Class ↦
        retainedOperators
          ((definition510Equation517PhysicalErrorRetainedDefinition511FiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact
    (definition510Equation517PhysicalErrorRetainedDefinition511FiberEquiv
      N ell s parameters).symm.summable_iff.mpr
        (retainedPointwiseSummable f z)

/-- Each regular Definition-5.11 fiber is pointwise summable whenever the
full strict-retained family is pointwise summable. -/
theorem
    definition510Equation517Physical_regularRetainedDefinition511FiberPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (definition511Class : Definition511F parameters ell s) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalRegularRetainedDefinition511FiberOperators
        retainedOperators definition511Class) := by
  intro f z
  exact
    (definition510Equation517Physical_regularRetainedDefinition511SigmaPointwiseSummable
      retainedOperators retainedPointwiseSummable f z).sigma_factor
        definition511Class

/-- Each exact-error Definition-5.11 fiber is pointwise summable whenever
the full strict-retained family is pointwise summable. -/
theorem
    definition510Equation517Physical_errorRetainedDefinition511FiberPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (definition511Class : Definition511FError parameters ell s) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalErrorRetainedDefinition511FiberOperators
        retainedOperators definition511Class) := by
  intro f z
  exact
    (definition510Equation517Physical_errorRetainedDefinition511SigmaPointwiseSummable
      retainedOperators retainedPointwiseSummable f z).sigma_factor
        definition511Class

/-! ## Exact pointwise `tsum` reindexing -/

/-- Exact pointwise reindexing of a convergent regular strict-retained
operator series over Definition-5.11 classes and their genuine fibers. -/
theorem
    definition510Equation517Physical_regularRetainedOperatorSeries_eq_definition511Sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalRegularRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        retainedOperators retainedPointwiseSummable f z =
      ∑' definition511Class : Definition511F parameters ell s,
        ∑' fiber :
            Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
              (N := N) definition511Class,
          definition510Equation517PhysicalRegularRetainedDefinition511FiberOperators
            retainedOperators definition511Class fiber f z := by
  let reindex :=
    definition510Equation517PhysicalRegularRetainedDefinition511FiberEquiv
      N ell s parameters
  calc
    definition57LinearOperatorSeries
        retainedOperators retainedPointwiseSummable f z =
        ∑' retained, retainedOperators retained f z := rfl
    _ = ∑' fiber, retainedOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq
        (fun retained ↦ retainedOperators retained f z)).symm
    _ = ∑' definition511Class,
          ∑' fiber,
            retainedOperators
              (reindex.symm ⟨definition511Class, fiber⟩) f z :=
      (definition510Equation517Physical_regularRetainedDefinition511SigmaPointwiseSummable
        retainedOperators retainedPointwiseSummable f z).tsum_sigma
    _ = ∑' definition511Class,
          ∑' fiber,
            definition510Equation517PhysicalRegularRetainedDefinition511FiberOperators
              retainedOperators definition511Class fiber f z := by
      rfl

/-- Exact pointwise reindexing of a convergent exact-error strict-retained
operator series over Definition-5.11 error classes and their genuine
fibers. -/
theorem
    definition510Equation517Physical_errorRetainedOperatorSeries_eq_definition511Sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalErrorRetainedClass
        N ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        retainedOperators retainedPointwiseSummable f z =
      ∑' definition511Class : Definition511FError parameters ell s,
        ∑' fiber :
            Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
              (N := N) definition511Class,
          definition510Equation517PhysicalErrorRetainedDefinition511FiberOperators
            retainedOperators definition511Class fiber f z := by
  let reindex :=
    definition510Equation517PhysicalErrorRetainedDefinition511FiberEquiv
      N ell s parameters
  calc
    definition57LinearOperatorSeries
        retainedOperators retainedPointwiseSummable f z =
        ∑' retained, retainedOperators retained f z := rfl
    _ = ∑' fiber, retainedOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq
        (fun retained ↦ retainedOperators retained f z)).symm
    _ = ∑' definition511Class,
          ∑' fiber,
            retainedOperators
              (reindex.symm ⟨definition511Class, fiber⟩) f z :=
      (definition510Equation517Physical_errorRetainedDefinition511SigmaPointwiseSummable
        retainedOperators retainedPointwiseSummable f z).tsum_sigma
    _ = ∑' definition511Class,
          ∑' fiber,
            definition510Equation517PhysicalErrorRetainedDefinition511FiberOperators
              retainedOperators definition511Class fiber f z := by
      rfl

end

end Boltzmann.HardSphere
