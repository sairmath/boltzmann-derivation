module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RegularError
public import Boltzmann.HardSphere.PenroseClasses

/-!
# From strict equation-(5.26) pair classes to Definition 5.11

The physical equation-(5.26) quotient remembers every particle label and
also remembers the discarded component of the printed pair.  Definition
5.11 uses the coarser Definition-3.3 equivalence on the retained molecule
alone.  Consequently there are canonical one-way maps from the strict
regular and error pair branches to the corresponding Definition-5.11
retained classes.

The construction first identifies a branch subtype of the pair quotient
with the quotient of raw pair representatives satisfying that branch
predicate.  It then forgets the discarded molecule, the all-label
preservation requirement, and the no-initial-link certificate.  No
injectivity, surjectivity, or equivalence statement is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Raw branch representatives -/

/-- Raw physical equation-(5.26) pair representatives whose retained
component belongs to the regular branch. -/
abbrev Definition510Equation526PhysicalRegularPairRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters //
    Definition57PhysicalExactIsFRepresentative
      parameters ell s pair.retained.1}

/-- Raw physical equation-(5.26) pair representatives whose retained
component belongs to the error branch. -/
abbrev Definition510Equation526PhysicalErrorPairRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters //
    Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s pair.retained.1}

/-- The strict componentwise physical relation restricted to raw regular
pair representatives. -/
def definition510Equation526PhysicalRegularPairRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Setoid (Definition510Equation526PhysicalRegularPairRepresentative
      N ell s parameters) :=
  Setoid.comap Subtype.val
    (definition510Equation526PhysicalPairSetoid N ell s parameters)

/-- The strict componentwise physical relation restricted to raw error pair
representatives. -/
def definition510Equation526PhysicalErrorPairRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Setoid (Definition510Equation526PhysicalErrorPairRepresentative
      N ell s parameters) :=
  Setoid.comap Subtype.val
    (definition510Equation526PhysicalPairSetoid N ell s parameters)

/-! ## Branch subtypes as quotients of raw branch representatives -/

/-- A regular subtype of the strict pair quotient is canonically the
quotient of raw regular pair representatives by the restricted strict
relation. -/
def definition510Equation526PhysicalRegularPairClassRepresentativeEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalRegularPairClass N ell s parameters ≃
      Quotient
        (definition510Equation526PhysicalRegularPairRepresentativeSetoid
          N ell s parameters) :=
  @Equiv.subtypeQuotientEquivQuotientSubtype
    (Definition510Equation526PhysicalPairRepresentative N ell s parameters)
    (fun pair ↦ Definition57PhysicalExactIsFRepresentative
      parameters ell s pair.retained.1)
    (definition510Equation526PhysicalPairSetoid N ell s parameters)
    (definition510Equation526PhysicalRegularPairRepresentativeSetoid
      N ell s parameters)
    Definition510Equation526PhysicalPairClassIsRegular
    (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl)

/-- An error subtype of the strict pair quotient is canonically the quotient
of raw error pair representatives by the restricted strict relation. -/
def definition510Equation526PhysicalErrorPairClassRepresentativeEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalErrorPairClass N ell s parameters ≃
      Quotient
        (definition510Equation526PhysicalErrorPairRepresentativeSetoid
          N ell s parameters) :=
  @Equiv.subtypeQuotientEquivQuotientSubtype
    (Definition510Equation526PhysicalPairRepresentative N ell s parameters)
    (fun pair ↦ Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s pair.retained.1)
    (definition510Equation526PhysicalPairSetoid N ell s parameters)
    (definition510Equation526PhysicalErrorPairRepresentativeSetoid
      N ell s parameters)
    Definition510Equation526PhysicalPairClassIsError
    (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl)

/-! ## Forgetful maps on raw branch representatives -/

/-- Forget the discarded component and the physical certificate of a raw
regular pair, retaining the literal Definition-5.7 representative used by
Definition 5.11. -/
def definition510Equation526PhysicalRegularPairRetainedRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalRegularPairRepresentative
      N ell s parameters) :
    Definition57ExactF parameters ell s :=
  ⟨pair.1.retained.1, pair.2.1⟩

/-- Forget the discarded component and the physical certificate of a raw
error pair, retaining the literal Definition-5.7 error representative used
by Definition 5.11. -/
def definition510Equation526PhysicalErrorPairRetainedRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalErrorPairRepresentative
      N ell s parameters) :
    Definition57ExactFError parameters ell s :=
  ⟨pair.1.retained.1, pair.2.1⟩

@[simp]
theorem definition510Equation526PhysicalRegularPairRetainedRepresentative_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalRegularPairRepresentative
      N ell s parameters) :
    (definition510Equation526PhysicalRegularPairRetainedRepresentative
      pair).1 = pair.1.retained.1 :=
  rfl

@[simp]
theorem definition510Equation526PhysicalErrorPairRetainedRepresentative_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalErrorPairRepresentative
      N ell s parameters) :
    (definition510Equation526PhysicalErrorPairRetainedRepresentative
      pair).1 = pair.1.retained.1 :=
  rfl

/-- Strict equivalence of raw regular pairs implies Definition-3.3
equivalence of their retained representatives.  This is the precise
well-definedness statement for the regular projection. -/
theorem definition510Equation526PhysicalRegularPairRetainedRepresentative_equivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second :
      Definition510Equation526PhysicalRegularPairRepresentative
        N ell s parameters}
    (equivalent :
      (definition510Equation526PhysicalRegularPairRepresentativeSetoid
        N ell s parameters).r first second) :
    LabeledMoleculeEquivalent
      (definition510Equation526PhysicalRegularPairRetainedRepresentative
        first).1
      (definition510Equation526PhysicalRegularPairRetainedRepresentative
        second).1 :=
  Definition510Equation526PhysicalPairEquivalent.retainedEquivalent
    equivalent

/-- Strict equivalence of raw error pairs implies Definition-3.3
equivalence of their retained representatives.  This is the precise
well-definedness statement for the error projection. -/
theorem definition510Equation526PhysicalErrorPairRetainedRepresentative_equivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second :
      Definition510Equation526PhysicalErrorPairRepresentative
        N ell s parameters}
    (equivalent :
      (definition510Equation526PhysicalErrorPairRepresentativeSetoid
        N ell s parameters).r first second) :
    LabeledMoleculeEquivalent
      (definition510Equation526PhysicalErrorPairRetainedRepresentative
        first).1
      (definition510Equation526PhysicalErrorPairRetainedRepresentative
        second).1 :=
  Definition510Equation526PhysicalPairEquivalent.retainedEquivalent
    equivalent

/-! ## Paper-facing Definition-5.11 projections -/

/-- Canonical one-way projection from a strict physical regular pair class
to the Definition-5.11 class of its retained molecule. -/
def definition510Equation526PhysicalRegularPairClassToDefinition511F
    {N ell s : ℕ} {parameters : Definition57Parameters} :
    Definition510Equation526PhysicalRegularPairClass N ell s parameters →
      Definition511F parameters ell s :=
  Quotient.map
      definition510Equation526PhysicalRegularPairRetainedRepresentative
      (fun _ _ equivalent ↦
        definition510Equation526PhysicalRegularPairRetainedRepresentative_equivalent
          equivalent) ∘
    definition510Equation526PhysicalRegularPairClassRepresentativeEquiv
      N ell s parameters

/-- Canonical one-way projection from a strict physical error pair class to
the Definition-5.11 error class of its retained molecule. -/
def definition510Equation526PhysicalErrorPairClassToDefinition511FError
    {N ell s : ℕ} {parameters : Definition57Parameters} :
    Definition510Equation526PhysicalErrorPairClass N ell s parameters →
      Definition511FError parameters ell s :=
  Quotient.map
      definition510Equation526PhysicalErrorPairRetainedRepresentative
      (fun _ _ equivalent ↦
        definition510Equation526PhysicalErrorPairRetainedRepresentative_equivalent
          equivalent) ∘
    definition510Equation526PhysicalErrorPairClassRepresentativeEquiv
      N ell s parameters

/-- Representative computation for the regular Definition-5.11
projection. -/
@[simp]
theorem definition510Equation526PhysicalRegularPairClassToDefinition511F_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s pair.retained.1) :
    definition510Equation526PhysicalRegularPairClassToDefinition511F
        ⟨definition510Equation526PhysicalPairClass pair, regular⟩ =
      definition511FClass parameters ell s
        ⟨pair.retained.1, regular.1⟩ :=
  rfl

/-- Representative computation for the error Definition-5.11
projection. -/
@[simp]
theorem definition510Equation526PhysicalErrorPairClassToDefinition511FError_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s pair.retained.1) :
    definition510Equation526PhysicalErrorPairClassToDefinition511FError
        ⟨definition510Equation526PhysicalPairClass pair, error⟩ =
      definition511FErrorClass parameters ell s
        ⟨pair.retained.1, error.1⟩ :=
  rfl

end

end Boltzmann.HardSphere
