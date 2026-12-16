module

public import Boltzmann.HardSphere.ExactPenroseEquation526RegularError
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Sums
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# Strict physical regular/error split after equation (5.26)

The corrected physical equation-(5.26) carrier is a quotient of an untagged
union of regular and error retained representatives.  Regularity and error
membership are invariant under the componentwise all-label-preserving
relation, so both predicates descend to pair classes.  Their exact
component-count clauses are disjoint; consequently every pair class belongs
to exactly one branch.

This file constructs the resulting multiplicity-free sum equivalence and
the signed summability/`tsum` split on strict physical pair classes.  It does
not identify these strict branches with the later Definition-3.3 quotient
classes and performs no non-root-label averaging.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Physical disjointness and quotient predicates -/

/-- A corrected physical regular representative cannot also be a corrected
physical error representative. -/
theorem definition57PhysicalExactIsFRepresentative_not_isFErrorRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s M) :
    ¬ Definition57PhysicalExactIsFErrorRepresentative parameters ell s M := by
  intro error
  exact definition57ExactIsFRepresentative_not_isFErrorRepresentative
    parameters ell s M regular.1 error.1

/-- Symmetric physical regular/error disjointness. -/
theorem definition57PhysicalExactIsFErrorRepresentative_not_isFRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s M) :
    ¬ Definition57PhysicalExactIsFRepresentative parameters ell s M := by
  intro regular
  exact definition57PhysicalExactIsFRepresentative_not_isFErrorRepresentative
    parameters ell s M regular error

/-- Regularity of the retained molecule descended to a strict physical pair
class. -/
def Definition510Equation526PhysicalPairClassIsRegular
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Prop :=
  Quotient.liftOn pairClass
    (fun pair ↦ Definition57PhysicalExactIsFRepresentative
      parameters ell s pair.retained.1)
    (by
      intro first second equivalent
      rcases equivalent.1 with ⟨retainedIso⟩
      exact propext
        (retainedIso.physicalExactIsFRepresentative_iff
          parameters ell s).symm)

/-- Error membership of the retained molecule descended to a strict physical
pair class. -/
def Definition510Equation526PhysicalPairClassIsError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Prop :=
  Quotient.liftOn pairClass
    (fun pair ↦ Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s pair.retained.1)
    (by
      intro first second equivalent
      rcases equivalent.1 with ⟨retainedIso⟩
      exact propext
        (retainedIso.physicalExactIsFErrorRepresentative_iff
          parameters ell s).symm)

@[simp]
theorem definition510Equation526PhysicalPairClassIsRegular_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassIsRegular
        (definition510Equation526PhysicalPairClass pair) ↔
      Definition57PhysicalExactIsFRepresentative
        parameters ell s pair.retained.1 :=
  Iff.rfl

@[simp]
theorem definition510Equation526PhysicalPairClassIsError_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassIsError
        (definition510Equation526PhysicalPairClass pair) ↔
      Definition57PhysicalExactIsFErrorRepresentative
        parameters ell s pair.retained.1 :=
  Iff.rfl

/-- Every strict physical pair class belongs to the untagged regular/error
union. -/
theorem definition510Equation526PhysicalPairClass_regular_or_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassIsRegular pairClass ∨
      Definition510Equation526PhysicalPairClassIsError pairClass := by
  refine Quotient.inductionOn pairClass ?_
  intro pair
  exact pair.retained.2

/-- The two strict physical pair-class predicates are disjoint. -/
theorem definition510Equation526PhysicalPairClass_not_regular_and_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    ¬ (Definition510Equation526PhysicalPairClassIsRegular pairClass ∧
      Definition510Equation526PhysicalPairClassIsError pairClass) := by
  refine Quotient.inductionOn pairClass ?_
  intro pair both
  exact definition57PhysicalExactIsFRepresentative_not_isFErrorRepresentative
    parameters ell s pair.retained.1 both.1 both.2

/-! ## Multiplicity-free branch equivalence -/

/-- The regular branch of the strict physical pair quotient. -/
abbrev Definition510Equation526PhysicalRegularPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pairClass : Definition510Equation526PhysicalPairClass N ell s parameters //
    Definition510Equation526PhysicalPairClassIsRegular pairClass}

/-- The error branch of the strict physical pair quotient. -/
abbrev Definition510Equation526PhysicalErrorPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pairClass : Definition510Equation526PhysicalPairClass N ell s parameters //
    Definition510Equation526PhysicalPairClassIsError pairClass}

/-- The untagged strict physical pair quotient is equivalent to the disjoint
sum of its regular and error branches. -/
def definition510Equation526PhysicalRegularErrorEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalPairClass N ell s parameters ≃
      Sum
        (Definition510Equation526PhysicalRegularPairClass
          N ell s parameters)
        (Definition510Equation526PhysicalErrorPairClass
          N ell s parameters) where
  toFun pairClass := by
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass
    · exact Sum.inl ⟨pairClass, regular⟩
    · exact Sum.inr
        ⟨pairClass,
          (definition510Equation526PhysicalPairClass_regular_or_error
            pairClass).resolve_left regular⟩
  invFun
    | Sum.inl regular => regular.1
    | Sum.inr error => error.1
  left_inv pairClass := by
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass <;>
      simp [regular]
  right_inv branch := by
    classical
    rcases branch with regular | error
    · simp [regular.2]
    · have notRegular :
          ¬ Definition510Equation526PhysicalPairClassIsRegular error.1 := by
        intro regular
        exact definition510Equation526PhysicalPairClass_not_regular_and_error
          error.1 ⟨regular, error.2⟩
      simp [notRegular]

@[simp]
theorem definition510Equation526PhysicalRegularErrorEquiv_symm_inl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (regular : Definition510Equation526PhysicalRegularPairClass
      N ell s parameters) :
    (definition510Equation526PhysicalRegularErrorEquiv
      N ell s parameters).symm (Sum.inl regular) = regular.1 :=
  rfl

@[simp]
theorem definition510Equation526PhysicalRegularErrorEquiv_symm_inr
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (error : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters) :
    (definition510Equation526PhysicalRegularErrorEquiv
      N ell s parameters).symm (Sum.inr error) = error.1 :=
  rfl

/-! ## Signed summability and branch splitting -/

/-- Summability on strict physical pair classes is equivalent to summability
on both disjoint branches. -/
theorem definition510Equation526Physical_pairSummable_iff_regular_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ) :
    Summable pairTerm ↔
      Summable (fun regular :
          Definition510Equation526PhysicalRegularPairClass
            N ell s parameters ↦ pairTerm regular.1) ∧
        Summable (fun error :
          Definition510Equation526PhysicalErrorPairClass
            N ell s parameters ↦ pairTerm error.1) := by
  let reindex := definition510Equation526PhysicalRegularErrorEquiv
    N ell s parameters
  let splitTerm : Sum
      (Definition510Equation526PhysicalRegularPairClass N ell s parameters)
      (Definition510Equation526PhysicalErrorPairClass N ell s parameters) →
        ℝ :=
    Sum.elim (fun regular ↦ pairTerm regular.1)
      (fun error ↦ pairTerm error.1)
  have composed : splitTerm ∘ reindex = pairTerm := by
    funext pairClass
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass <;>
      simp [reindex, splitTerm,
        definition510Equation526PhysicalRegularErrorEquiv, regular]
  constructor
  · intro pairSummable
    have splitSummable : Summable splitTerm := by
      apply reindex.summable_iff.mp
      simpa [composed] using pairSummable
    exact ⟨splitSummable.comp_injective Sum.inl_injective,
      splitSummable.comp_injective Sum.inr_injective⟩
  · rintro ⟨regularSummable, errorSummable⟩
    have splitSummable : Summable splitTerm :=
      Summable.sum splitTerm regularSummable errorSummable
    have composedSummable : Summable (splitTerm ∘ reindex) :=
      reindex.summable_iff.mpr splitSummable
    simpa [composed] using composedSummable

/-- Exact multiplicity-free regular/error decomposition of a convergent
signed series over strict physical pair classes. -/
theorem definition510Equation526Physical_tsum_eq_regular_add_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (pairSummable : Summable pairTerm) :
    (∑' pairClass, pairTerm pairClass) =
      (∑' regular : Definition510Equation526PhysicalRegularPairClass
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526PhysicalErrorPairClass
          N ell s parameters, pairTerm error.1 := by
  let reindex := definition510Equation526PhysicalRegularErrorEquiv
    N ell s parameters
  let splitTerm : Sum
      (Definition510Equation526PhysicalRegularPairClass N ell s parameters)
      (Definition510Equation526PhysicalErrorPairClass N ell s parameters) →
        ℝ :=
    Sum.elim (fun regular ↦ pairTerm regular.1)
      (fun error ↦ pairTerm error.1)
  have composed : splitTerm ∘ reindex = pairTerm := by
    funext pairClass
    classical
    by_cases regular :
        Definition510Equation526PhysicalPairClassIsRegular pairClass <;>
      simp [reindex, splitTerm,
        definition510Equation526PhysicalRegularErrorEquiv, regular]
  have branchSummable :=
    (definition510Equation526Physical_pairSummable_iff_regular_error
      pairTerm).mp pairSummable
  have splitHasSum : HasSum splitTerm
      ((∑' regular : Definition510Equation526PhysicalRegularPairClass
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526PhysicalErrorPairClass
          N ell s parameters, pairTerm error.1) :=
    branchSummable.1.hasSum.sum branchSummable.2.hasSum
  calc
    (∑' pairClass, pairTerm pairClass) =
        ∑' pairClass, splitTerm (reindex pairClass) := by
      apply tsum_congr
      intro pairClass
      exact congrFun composed.symm pairClass
    _ = ∑' branch, splitTerm branch := reindex.tsum_eq splitTerm
    _ = (∑' regular : Definition510Equation526PhysicalRegularPairClass
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526PhysicalErrorPairClass
          N ell s parameters, pairTerm error.1 :=
      splitHasSum.tsum_eq

end

end Boltzmann.HardSphere
