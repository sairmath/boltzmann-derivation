module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceIsomorphism

/-!
# Conditional physical bijection boundary for equation (5.25)

The strict physical source quotient for equation (5.25) remembers the
bounded base, the selected Penrose forest, the physical overlap order, and
the complete creation-witness transport.  Its forgetful map to strict
physical created-target classes is already known to be surjective.  The
remaining assertion needed for the strict intermediate reindexing underlying
equation (5.25) is precisely that
this quotient map is injective.

This file records that assertion as a proposition-valued boundary and
derives the corresponding equivalence.  It does not construct an inhabitant
of the boundary.  Equivalently, one could prove at the raw level that
physical equivalence of the two forgotten targets determines a complete
source-presentation isomorphism; that stronger semantic criterion is stated
separately and is shown to imply quotient injectivity, but is not asserted.

All objects in this file belong to the strict all-physical-label
presentation layer used to make the Definition-5.7 carriers finite and
isomorphism-invariant.  They are not the later Definition-3.3 quotient,
whose equivalence preserves only intrinsic root-line labels.  Passing to
that coarser quotient still requires the paper's non-root relabeling
symmetry argument.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## A sufficient raw semantic uniqueness criterion -/

/-- The raw semantic form of uniqueness for the physical equation-(5.25)
source presentation.

It says that a complete physical isomorphism of the forgotten created
targets determines the stronger source relation, including transport of the
base, selected forest, physical overlap order, schedules, edge ancestry, and
final O-atom ownership.  This proposition is only named here; no inhabitant
is claimed. -/
def Definition510Equation525PhysicalRawUniquenessCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      Definition510Equation525PhysicalSourceEquivalent first second

/-- The raw semantic uniqueness criterion implies injectivity of the strict
source-class forgetful map.  The proof uses both quotient equality
characterizations: equality of created classes gives target equivalence,
and the criterion upgrades that equivalence to equality of source classes.
-/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_implies_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion : Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N) :
    Function.Injective
      (definition510Equation525PhysicalForgetSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro firstClass secondClass
  refine Quotient.inductionOn₂ firstClass secondClass ?_
  intro first second classes_eq
  apply (definition510Equation525PhysicalSourceClass_eq_iff
    first second).2
  apply criterion first second
  apply (definition510Equation525PhysicalCreatedClass_eq_iff
    (definition510Equation525PhysicalForget first)
    (definition510Equation525PhysicalForget second)).1
  change definition510Equation525PhysicalForgetClass first =
    definition510Equation525PhysicalForgetClass second at classes_eq
  exact classes_eq

/-- Conversely, quotient-level injectivity recovers the raw semantic
criterion.  Hence the criterion does not add hidden data beyond the exact
remaining injectivity obligation. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_of_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (injective : Function.Injective
      (definition510Equation525PhysicalForgetSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N))) :
    Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N := by
  intro first second targets_equivalent
  apply (definition510Equation525PhysicalSourceClass_eq_iff
    first second).1
  apply injective
  change definition510Equation525PhysicalForgetClass first =
    definition510Equation525PhysicalForgetClass second
  apply (definition510Equation525PhysicalCreatedClass_eq_iff
    (definition510Equation525PhysicalForget first)
    (definition510Equation525PhysicalForget second)).2
  exact targets_equivalent

/-- Raw semantic uniqueness is logically equivalent to injectivity of the
strict source-class forgetful map. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_iff_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalRawUniquenessCriterion
        N ell s parameters s_le_N ↔
      Function.Injective
        (definition510Equation525PhysicalForgetSourceClass
          (N := N) (ell := ell) (s := s)
          (parameters := parameters) (s_le_N := s_le_N)) :=
  ⟨definition510Equation525PhysicalRawUniquenessCriterion_implies_injective,
    definition510Equation525PhysicalRawUniquenessCriterion_of_injective⟩

/-! ## The exact quotient-level boundary -/

/-- The sole remaining strict-physical uniqueness obligation for the last
reindexing in equation (5.25): forgetting a complete source-presentation
class is injective.

Surjectivity is already a theorem because the created representative carrier
is defined as the exact image of raw source presentations.  This structure
is proposition-valued and no inhabitant is constructed in this file. -/
structure Definition510Equation525PhysicalBijectionBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop where
  injective : Function.Injective
    (definition510Equation525PhysicalForgetSourceClass
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))

namespace Definition510Equation525PhysicalBijectionBoundary

/-- A raw semantic uniqueness proof supplies the exact quotient-level
boundary.  This is an implication, not an assertion that the criterion
holds. -/
theorem ofRawUniquenessCriterion
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion : Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N where
  injective :=
    definition510Equation525PhysicalRawUniquenessCriterion_implies_injective
      criterion

/-- A supplied quotient-level boundary yields the equivalent raw semantic
uniqueness criterion.  This remains conditional on `boundary`. -/
theorem rawUniquenessCriterion
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalRawUniquenessCriterion_of_injective
    boundary.injective

/-- The exact strict-physical equivalence underlying the last reindexing of
equation (5.25), conditional on the explicit injectivity boundary and
the already proved image surjectivity theorem. -/
def equiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N :=
  Equiv.ofBijective
    (definition510Equation525PhysicalForgetSourceClass
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))
    ⟨boundary.injective,
      definition510Equation525PhysicalForgetSourceClass_surjective⟩

/-- The forward map of the conditional equivalence is definitionally the
strict physical forgetful map. -/
@[simp]
theorem equiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    boundary.equiv sourceClass =
      definition510Equation525PhysicalForgetSourceClass sourceClass :=
  rfl

/-- On a canonical raw source class, the forward equivalence is the
canonical created class of its forgotten target. -/
@[simp]
theorem equiv_sourceClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    boundary.equiv
        (definition510Equation525PhysicalSourceClass source) =
      definition510Equation525PhysicalForgetClass source := by
  rw [equiv_apply,
    definition510Equation525PhysicalForgetSourceClass_mk]

/-- The source class recovered from a created class forgets back to that
same created class.  This is a quotient-class law; it does not choose or
identify a literal raw representative. -/
@[simp]
theorem recoveredCreatedClass_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetSourceClass
        (boundary.equiv.symm createdClass) = createdClass := by
  rw [← equiv_apply]
  exact boundary.equiv.apply_symm_apply createdClass

/-- Recovering from the forgotten class of any strict source class returns
that same strict source class. -/
@[simp]
theorem recoveredSourceClass_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    boundary.equiv.symm
        (definition510Equation525PhysicalForgetSourceClass sourceClass) =
      sourceClass := by
  rw [← equiv_apply]
  exact boundary.equiv.symm_apply_apply sourceClass

/-- Representative-level spelling of `recoveredSourceClass_eq`: canonical
quotienting after recovery returns the canonical class of the original raw
source presentation.  It asserts no equality of raw presentations. -/
@[simp]
theorem recoveredSourceRepresentativeClass_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    boundary.equiv.symm
        (definition510Equation525PhysicalForgetClass source) =
      definition510Equation525PhysicalSourceClass source := by
  rw [← equiv_sourceClass]
  exact boundary.equiv.symm_apply_apply
    (definition510Equation525PhysicalSourceClass source)

end Definition510Equation525PhysicalBijectionBoundary

end

end Boltzmann.HardSphere
