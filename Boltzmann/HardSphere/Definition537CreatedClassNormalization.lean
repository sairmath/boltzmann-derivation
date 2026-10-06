module

public import Boltzmann.HardSphere.Definition537PairRepresentativeNormalization
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525PaperRootCarrier

/-!
# The ambient normalization action on equation-(5.25) created classes

Continuing the decomposition of the regular equation-(5.37) support-transport
hypothesis.  The projection half is already a theorem.  The remaining half is
about the paper-root carrier, and tracing it to its root gives two obligations
of very different character, which this module separates.

The realized pair carrier is the range of the equation-(5.26) forward map on
paper-root created classes.  So preserving realized membership under the
ambient action needs, first, an action on paper-root created classes, and
second, naturality of the forward map for it.

This module settles the first, modulo one clearly identified primitive
obligation, and proves the part of it that is genuinely provable here.

What is not provable here.  Membership in the equation-(5.25) created carrier
is an existential over a physical base, a selection forest, and a certified
creation realization with the given literal target.  Relabeling the target
means relabeling the base and transporting the whole creation trace, which is
one of the standing open obligations of the development and not something the
label action can supply on its own.  It is recorded as the named hypothesis
`Definition510Equation525PhysicalCreatedPredicateAmbientInvariant`.

What is provable here.  Given that hypothesis, the action on created
representatives descends to created classes, and -- this is the actual content
-- it restricts to the *paper-root* subcarrier with no further assumption.  The
paper-root condition says the root labels form the initial segment `[s]`, and
an admissible ambient permutation fixes every label in `Finset.Icc 1 s`, so the
condition is preserved outright.

The forward-map naturality remains open and is not stated here.  Note for
whoever picks it up: the forward map is defined through a *selected* split, so
naturality cannot be checked on the selection directly; the available route is
the choice-independence theorem, which identifies the forward map with the pair
projection of every explicit split boundary, together with a proof that the
relabeling of a split is again a split.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-! ## The primitive obligation -/

/-- The equation-(5.25) created carrier is closed under an ambient label
permutation.

Not proved.  Unfolding the created predicate, a witness for the relabeled
target requires a relabeled physical base, a selection forest over it, and a
transported certified creation realization.  Constructing those is the standing
creation-trace transport obligation; it is independent of the label action and
is not derivable from it. -/
def Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
    (N ell s : ℕ) (parameters : Definition57Parameters) (s_le_N : s ≤ N)
    (sigma : Equiv.Perm ℕ) : Prop :=
  ∀ target : LabeledMolecule,
    Definition510Equation525PhysicalCreatedPredicate N ell s parameters s_le_N
        target →
      Definition510Equation525PhysicalCreatedPredicate N ell s parameters
        s_le_N (target.postcomposeLabels sigma)

/-! ## The action on created representatives and classes -/

/-- Postcomposition by an ambient permutation, on created representatives. -/
def Definition510Equation525PhysicalCreatedRepresentative.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N :=
  ⟨target.1.postcomposeLabels sigma, invariant target.1 target.2⟩

@[simp]
theorem Definition510Equation525PhysicalCreatedRepresentative.normalize_val
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    (Definition510Equation525PhysicalCreatedRepresentative.normalize invariant
        target).1 =
      target.1.postcomposeLabels sigma := rfl

/-- The action descends to the equation-(5.25) created class. -/
def Definition510Equation525PhysicalCreatedClass.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N :=
  Quotient.map
    (fun target ↦
      Definition510Equation525PhysicalCreatedRepresentative.normalize invariant
        target)
    (fun _ _ equivalent ↦
      Boltzmann.Molecule.PhysicalLabeledMoleculeEquivalent.postcomposeLabels
        equivalent sigma)
    createdClass

/-! ## The paper-root condition is preserved with no further assumption -/

/-- An admissible ambient permutation preserves the paper-root condition on
created classes.

This is the provable half of the paper-root obligation.  The condition is that
the root labels form the initial segment `[s]`, and the permutation fixes every
label of `Finset.Icc 1 s`, so the root label set is fixed pointwise. -/
theorem definition510Equation525PhysicalCreatedClassHasPaperRoots_normalize
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N)
    (hasPaperRoots :
      Definition510Equation525PhysicalCreatedClassHasPaperRoots createdClass) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots
      (Definition510Equation525PhysicalCreatedClass.normalize invariant
        createdClass) := by
  refine Quotient.inductionOn createdClass
    (motive := fun candidate ↦
      Definition510Equation525PhysicalCreatedClassHasPaperRoots candidate →
        Definition510Equation525PhysicalCreatedClassHasPaperRoots
          (Definition510Equation525PhysicalCreatedClass.normalize invariant
            candidate))
    ?_ hasPaperRoots
  intro target initial
  exact Definition57RootLabelsAreInitialSegment.postcomposeLabels
    (definition537AmbientNormalization_root_fixed admissible.fixes_root initial)
    initial

/-- The action restricts to the paper-root created subcarrier. -/
def Definition510Equation525PhysicalPaperRootCreatedClass.normalize
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (invariant : Definition510Equation525PhysicalCreatedPredicateAmbientInvariant
      N ell s parameters s_le_N sigma)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N :=
  ⟨Definition510Equation525PhysicalCreatedClass.normalize invariant
      createdClass.1,
    definition510Equation525PhysicalCreatedClassHasPaperRoots_normalize
      admissible invariant createdClass.1 createdClass.2⟩

end

end Boltzmann.HardSphere
