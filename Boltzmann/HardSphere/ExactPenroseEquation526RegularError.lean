module

public import Boltzmann.HardSphere.ExactPenroseEquation525526Sums

/-!
# The multiplicity-free regular/error split after equation (5.26)

The retained carrier in equation (5.26) is an untagged union.  To split the
subsequent series into the regular and error contributions, one must first
prove that the two exact Definition-5.7 predicates are disjoint.  This file
proves that fact from the strict-versus-saturated component-count clauses and
then derives the exact sum-type reindexing without duplicating a molecule.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Disjointness of the exact representative predicates -/

/-- A literal exact Definition-5.7 representative cannot be both regular and
error: the error predicate supplies a component with exactly `Lambda`
clusters, while the regular predicate makes every component strictly smaller
than `Lambda`. -/
theorem definition57ExactIsFRepresentative_not_isFErrorRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule)
    (regular : Definition57ExactIsFRepresentative parameters ell s M) :
    ¬ Definition57ExactIsFErrorRepresentative parameters ell s M := by
  intro error
  rcases error.2.2 with ⟨component, saturated, _unique⟩
  exact (Nat.ne_of_lt (regular.2 component)) saturated

/-- Symmetric form of exact regular/error disjointness. -/
theorem definition57ExactIsFErrorRepresentative_not_isFRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule)
    (error : Definition57ExactIsFErrorRepresentative parameters ell s M) :
    ¬ Definition57ExactIsFRepresentative parameters ell s M := by
  intro regular
  exact definition57ExactIsFRepresentative_not_isFErrorRepresentative
    parameters ell s M regular error

/-! ## Exact pair carriers for the two branches -/

/-- The regular part of the literal equation-(5.26) pair carrier. -/
abbrev Definition510Equation526RegularPairIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pair : Definition510Equation526PairIndex N ell s parameters //
    Definition57ExactIsFRepresentative parameters ell s
      pair.retained.1}

/-- The error part of the literal equation-(5.26) pair carrier. -/
abbrev Definition510Equation526ErrorPairIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {pair : Definition510Equation526PairIndex N ell s parameters //
    Definition57ExactIsFErrorRepresentative parameters ell s
      pair.retained.1}

/-- The untagged pair carrier is equivalent to the disjoint sum of its
regular and error subtypes.  The disjointness theorem is what makes the
right branch canonical and prevents multiplicity at the split. -/
def definition510Equation526RegularErrorEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PairIndex N ell s parameters ≃
      Sum
        (Definition510Equation526RegularPairIndex N ell s parameters)
        (Definition510Equation526ErrorPairIndex N ell s parameters) where
  toFun pair := by
    classical
    by_cases regular : Definition57ExactIsFRepresentative
        parameters ell s pair.retained.1
    · exact Sum.inl ⟨pair, regular⟩
    · exact Sum.inr ⟨pair, pair.retained.2.resolve_left regular⟩
  invFun
    | Sum.inl regular => regular.1
    | Sum.inr error => error.1
  left_inv pair := by
    classical
    by_cases regular : Definition57ExactIsFRepresentative
        parameters ell s pair.retained.1 <;>
      simp [regular]
  right_inv branch := by
    classical
    rcases branch with regular | error
    · simp [regular.2]
    · have notRegular : ¬ Definition57ExactIsFRepresentative
          parameters ell s error.1.retained.1 :=
        definition57ExactIsFErrorRepresentative_not_isFRepresentative
          parameters ell s error.1.retained.1 error.2
      simp [notRegular]

@[simp]
theorem definition510Equation526RegularErrorEquiv_symm_inl
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (regular : Definition510Equation526RegularPairIndex
      N ell s parameters) :
    (definition510Equation526RegularErrorEquiv
      N ell s parameters).symm (Sum.inl regular) = regular.1 :=
  rfl

@[simp]
theorem definition510Equation526RegularErrorEquiv_symm_inr
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (error : Definition510Equation526ErrorPairIndex
      N ell s parameters) :
    (definition510Equation526RegularErrorEquiv
      N ell s parameters).symm (Sum.inr error) = error.1 :=
  rfl

/-! ## Signed summability and series splitting -/

/-- Summability on the untagged equation-(5.26) pair carrier is equivalent
to summability of both disjoint branches. -/
theorem definition510Equation526_pairSummable_iff_regular_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PairIndex
      N ell s parameters → ℝ) :
    Summable pairTerm ↔
      Summable (fun regular : Definition510Equation526RegularPairIndex
        N ell s parameters => pairTerm regular.1) ∧
      Summable (fun error : Definition510Equation526ErrorPairIndex
        N ell s parameters => pairTerm error.1) := by
  let reindex := definition510Equation526RegularErrorEquiv
    N ell s parameters
  let splitTerm : Sum
      (Definition510Equation526RegularPairIndex N ell s parameters)
      (Definition510Equation526ErrorPairIndex N ell s parameters) → ℝ :=
    Sum.elim (fun regular => pairTerm regular.1)
      (fun error => pairTerm error.1)
  have composed : splitTerm ∘ reindex = pairTerm := by
    funext pair
    classical
    by_cases regular : Definition57ExactIsFRepresentative
        parameters ell s pair.retained.1 <;>
      simp [reindex, splitTerm, definition510Equation526RegularErrorEquiv,
        regular]
  constructor
  · intro pairSummable
    have splitSummable : Summable splitTerm := by
      apply reindex.summable_iff.mp
      simpa [composed] using pairSummable
    constructor
    · exact splitSummable.comp_injective Sum.inl_injective
    · exact splitSummable.comp_injective Sum.inr_injective
  · rintro ⟨regularSummable, errorSummable⟩
    have splitSummable : Summable splitTerm :=
      Summable.sum splitTerm regularSummable errorSummable
    have composedSummable : Summable (splitTerm ∘ reindex) :=
      reindex.summable_iff.mpr splitSummable
    simpa [composed] using composedSummable

/-- The exact regular/error decomposition of a convergent signed series over
the equation-(5.26) pair carrier. -/
theorem definition510Equation526_tsum_eq_regular_add_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PairIndex
      N ell s parameters → ℝ)
    (pairSummable : Summable pairTerm) :
    (∑' pair, pairTerm pair) =
      (∑' regular : Definition510Equation526RegularPairIndex
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526ErrorPairIndex
          N ell s parameters, pairTerm error.1 := by
  let reindex := definition510Equation526RegularErrorEquiv
    N ell s parameters
  let splitTerm : Sum
      (Definition510Equation526RegularPairIndex N ell s parameters)
      (Definition510Equation526ErrorPairIndex N ell s parameters) → ℝ :=
    Sum.elim (fun regular => pairTerm regular.1)
      (fun error => pairTerm error.1)
  have composed : splitTerm ∘ reindex = pairTerm := by
    funext pair
    classical
    by_cases regular : Definition57ExactIsFRepresentative
        parameters ell s pair.retained.1 <;>
      simp [reindex, splitTerm, definition510Equation526RegularErrorEquiv,
        regular]
  have branchSummable :=
    (definition510Equation526_pairSummable_iff_regular_error pairTerm).mp
      pairSummable
  have splitHasSum : HasSum splitTerm
      ((∑' regular : Definition510Equation526RegularPairIndex
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526ErrorPairIndex
          N ell s parameters, pairTerm error.1) :=
    branchSummable.1.hasSum.sum branchSummable.2.hasSum
  calc
    (∑' pair, pairTerm pair) =
        ∑' pair, splitTerm (reindex pair) := by
      apply tsum_congr
      intro pair
      exact congrFun composed pair |>.symm
    _ = ∑' branch, splitTerm branch := reindex.tsum_eq splitTerm
    _ = (∑' regular : Definition510Equation526RegularPairIndex
          N ell s parameters, pairTerm regular.1) +
        ∑' error : Definition510Equation526ErrorPairIndex
          N ell s parameters, pairTerm error.1 := splitHasSum.tsum_eq

/-! ## One-layer retained carriers for equation (5.17) -/

/-- The retained molecule of a regular equation-(5.26) pair, packaged on
the exact one-layer carrier required by the associated and Penrose
operators.  Positivity and both layer equalities are extracted from the
literal `F_Lambda` representative proof. -/
def definition510Equation526RegularRetainedOneLayer
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526RegularPairIndex
      N ell s parameters) :
    Definition57OneLayerMolecule ell where
  molecule := pair.1.retained.1
  layer_positive := pair.2.1.1
  lowestLayer_eq := pair.2.1.2.1.1
  highestLayer_eq := pair.2.1.2.1.2

@[simp]
theorem definition510Equation526RegularRetainedOneLayer_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526RegularPairIndex
      N ell s parameters) :
    (definition510Equation526RegularRetainedOneLayer pair).molecule =
      pair.1.retained.1 :=
  rfl

/-- The retained molecule of an error equation-(5.26) pair, packaged on the
same exact one-layer carrier.  This uses the common clauses of the literal
`F_Lambda^err` representative and does not weaken its saturated-component
condition. -/
def definition510Equation526ErrorRetainedOneLayer
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526ErrorPairIndex
      N ell s parameters) :
    Definition57OneLayerMolecule ell where
  molecule := pair.1.retained.1
  layer_positive := pair.2.1.1
  lowestLayer_eq := pair.2.1.2.1.1
  highestLayer_eq := pair.2.1.2.1.2

@[simp]
theorem definition510Equation526ErrorRetainedOneLayer_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526ErrorPairIndex
      N ell s parameters) :
    (definition510Equation526ErrorRetainedOneLayer pair).molecule =
      pair.1.retained.1 :=
  rfl

end

end Boltzmann.HardSphere
