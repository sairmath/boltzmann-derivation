module

public import Boltzmann.HardSphere.PenroseMolecules

/-!
# Ordered operator regrouping for equation (5.28)

Equation (5.28) is an identity of noncommuting operators.  The component
operators may first be permuted only after proving the relevant commutation
laws, and the discarded block may be moved to the right of the retained
multiplier only after proving that it commutes with that multiplier.

This file isolates the exact algebraic argument.  It does not assert any
physical commutation theorem: downstream molecule realizations must supply
those hypotheses from disjoint coordinate support.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- Two Definition-5.7 operators commute in the literal composition order. -/
def Definition57OperatorsCommute {X : Type*}
    (first second : Definition57LinearOperator X) : Prop :=
  first.comp second = second.comp first

theorem definition57OperatorsCommute_symm {X : Type*}
    {first second : Definition57LinearOperator X}
    (h : Definition57OperatorsCommute first second) :
    Definition57OperatorsCommute second first := by
  exact Eq.symm h

/-- Multiplication operators commute because their real-valued multipliers
commute pointwise. -/
theorem definition57MultiplicationOperators_commute {X : Type*}
    (first second : Definition57Function X) :
    Definition57OperatorsCommute
      (definition57MultiplicationOperator first)
      (definition57MultiplicationOperator second) := by
  apply LinearMap.ext
  intro f
  funext z
  change first z * (second z * f z) = second z * (first z * f z)
  ring

/-- A linear operator commutes with multiplication by `multiplier` exactly
when it carries multiplication by that function through pointwise. This is
the downstream support/invariance obligation for moving discarded transport
past the retained multiplier in equation (5.28). -/
theorem definition57Operator_commutesWithMultiplication_iff {X : Type*}
    (operator : Definition57LinearOperator X)
    (multiplier : Definition57Function X) :
    Definition57OperatorsCommute operator
        (definition57MultiplicationOperator multiplier) ↔
      ∀ (f : Definition57Function X) (z : X),
        operator (fun z0 ↦ multiplier z0 * f z0) z =
          multiplier z * operator f z := by
  constructor
  · intro hcommute f z
    have happly := congrArg
      (fun composed : Definition57LinearOperator X => composed f) hcommute
    exact congrFun happly z
  · intro hpointwise
    apply LinearMap.ext
    intro f
    funext z
    exact hpointwise f z

/-- Swapping adjacent operators preserves the ordered composition when the
two operators commute. -/
theorem definition57ComposeOperators_swap {X : Type*}
    (first second : Definition57LinearOperator X)
    (rest : List (Definition57LinearOperator X))
    (hcommute : Definition57OperatorsCommute first second) :
    definition57ComposeOperators (first :: second :: rest) =
      definition57ComposeOperators (second :: first :: rest) := by
  apply LinearMap.ext
  intro f
  funext z
  have happly := congrArg
    (fun operator : Definition57LinearOperator X =>
      operator (definition57ComposeOperators rest f)) hcommute
  exact congrFun happly z

/-- A permutation of a finite operator list preserves its ordered
composition when every pair of operators in the source list commutes.

The commutation premise is intentionally explicit.  List permutation alone
is not sound for the noncommutative composition appearing in (5.28). -/
theorem definition57ComposeOperators_eq_of_perm_of_pairwise_commute
    {X : Type*}
    {source target : List (Definition57LinearOperator X)}
    (permutation : source.Perm target)
    (hcommute : ∀ first ∈ source, ∀ second ∈ source,
      Definition57OperatorsCommute first second) :
    definition57ComposeOperators source =
      definition57ComposeOperators target := by
  induction permutation with
  | nil => rfl
  | cons operator permutation ih =>
      simp only [definition57ComposeOperators_cons]
      rw [ih]
      intro first hfirst second hsecond
      exact hcommute first (by simp [hfirst]) second (by simp [hsecond])
  | swap first second rest =>
      apply definition57ComposeOperators_swap
      exact Eq.symm (hcommute first (by simp) second (by simp))
  | trans firstPermutation secondPermutation firstIh secondIh =>
      rw [firstIh hcommute]
      apply secondIh
      intro first hfirst second hsecond
      apply hcommute first _ second _
      · exact firstPermutation.mem_iff.mpr hfirst
      · exact firstPermutation.mem_iff.mpr hsecond

/-- If every operator in a list commutes with a fixed middle operator, then
their ordered composition commutes with that middle operator. -/
theorem definition57ComposeOperators_commutes_with {X : Type*}
    (operators : List (Definition57LinearOperator X))
    (middle : Definition57LinearOperator X)
    (hcommute : ∀ operator ∈ operators,
      Definition57OperatorsCommute operator middle) :
    Definition57OperatorsCommute
      (definition57ComposeOperators operators) middle := by
  induction operators with
  | nil =>
      apply LinearMap.ext
      intro f
      rfl
  | cons operator rest ih =>
      have hoperator : Definition57OperatorsCommute operator middle :=
        hcommute operator (by simp)
      have hrest : Definition57OperatorsCommute
          (definition57ComposeOperators rest) middle := by
        apply ih
        intro member hmember
        exact hcommute member (by simp [hmember])
      apply LinearMap.ext
      intro f
      have hrestApply :
          definition57ComposeOperators rest (middle f) =
            middle (definition57ComposeOperators rest f) := congrArg
        (fun composed : Definition57LinearOperator X => composed f) hrest
      have hoperatorApply :
          operator (middle (definition57ComposeOperators rest f)) =
            middle (operator (definition57ComposeOperators rest f)) := congrArg
        (fun composed : Definition57LinearOperator X =>
          composed (definition57ComposeOperators rest f)) hoperator
      exact congrArg operator hrestApply |>.trans hoperatorApply

/-- Pointwise support/invariance laws for every member of a block imply that
the whole ordered block commutes with the same multiplication operator. -/
theorem definition57ComposeOperators_commutesWithMultiplication {X : Type*}
    (operators : List (Definition57LinearOperator X))
    (multiplier : Definition57Function X)
    (hpointwise : ∀ operator ∈ operators,
      ∀ (f : Definition57Function X) (z : X),
        operator (fun z0 ↦ multiplier z0 * f z0) z =
          multiplier z * operator f z) :
    Definition57OperatorsCommute
      (definition57ComposeOperators operators)
      (definition57MultiplicationOperator multiplier) := by
  apply definition57ComposeOperators_commutes_with
  intro operator hoperator
  exact (definition57Operator_commutesWithMultiplication_iff
    operator multiplier).mpr (hpointwise operator hoperator)

/-- Exact abstract regrouping used in equation (5.28).

`full` is the printed ordered list of all cluster operators.  Its operators
are first permuted into the retained block followed by the discarded block;
this requires pairwise commutation.  The discarded block is then moved
across `middle`, which requires the second commutation premise.  On function
application, the discarded block acts first, then `middle`, and finally the
retained block. -/
theorem definition57Equation528_ordered_regrouping {X : Type*}
    (full retained discarded : List (Definition57LinearOperator X))
    (middle : Definition57LinearOperator X)
    (partition : full.Perm (retained ++ discarded))
    (componentCommute : ∀ first ∈ full, ∀ second ∈ full,
      Definition57OperatorsCommute first second)
    (discardedCommuteMiddle : ∀ operator ∈ discarded,
      Definition57OperatorsCommute operator middle) :
    (definition57ComposeOperators full).comp middle =
      (definition57ComposeOperators retained).comp
        (middle.comp (definition57ComposeOperators discarded)) := by
  rw [definition57ComposeOperators_eq_of_perm_of_pairwise_commute
    partition componentCommute]
  rw [definition57ComposeOperators_append]
  have hdiscarded := definition57ComposeOperators_commutes_with
    discarded middle discardedCommuteMiddle
  apply LinearMap.ext
  intro f
  have hcommuteApply :
      definition57ComposeOperators discarded (middle f) =
        middle (definition57ComposeOperators discarded f) := congrArg
    (fun composed : Definition57LinearOperator X => composed f) hdiscarded
  exact congrArg (definition57ComposeOperators retained) hcommuteApply

/-- Pointwise form of the equation-(5.28) regrouping.  It exposes the
right-to-left evaluation order without imposing commutativity on arbitrary
operators. -/
theorem definition57Equation528_ordered_regrouping_apply {X : Type*}
    (full retained discarded : List (Definition57LinearOperator X))
    (middle : Definition57LinearOperator X)
    (partition : full.Perm (retained ++ discarded))
    (componentCommute : ∀ first ∈ full, ∀ second ∈ full,
      Definition57OperatorsCommute first second)
    (discardedCommuteMiddle : ∀ operator ∈ discarded,
      Definition57OperatorsCommute operator middle)
    (f : Definition57Function X) :
    definition57ComposeOperators full (middle f) =
      definition57ComposeOperators retained
        (middle (definition57ComposeOperators discarded f)) := by
  have h := definition57Equation528_ordered_regrouping
    full retained discarded middle partition componentCommute
      discardedCommuteMiddle
  exact congrArg (fun operator : Definition57LinearOperator X => operator f) h

end

end Boltzmann.HardSphere
