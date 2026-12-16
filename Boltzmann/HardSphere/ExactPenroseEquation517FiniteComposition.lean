module

public import Boltzmann.HardSphere.ExactPenroseEquation517PhysicalCarriers

/-!
# Finite operator composition toward equation (5.17)

Inserting the finite expansion (5.6) beneath an operator attached to a
retained molecule needs only finite linear algebra.  This file packages a
finite sum of Definition-5.7 operators and proves that left composition and
real scalar multiplication distribute over it.

An explicit `Definition55FiniteEnumeration I` also turns a family indexed by
`I` into a finite operator sum.  Its pointwise summability is derived from
the enumeration, and the finite sum is identified with the corresponding
pointwise `tsum` operator.

No theorem below interchanges an arbitrary infinite sum with a linear map,
and no family is identified with the physical summands in equation (5.6).
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Finset-indexed operator sums -/

/-- A finite sum of real linear operators over an explicitly supplied
finset. -/
def definition57FiniteLinearOperatorSum
    {Index X : Type*} (indices : Finset Index)
    (operators : Index → Definition57LinearOperator X) :
    Definition57LinearOperator X :=
  ∑ index ∈ indices, operators index

@[simp]
theorem definition57FiniteLinearOperatorSum_apply
    {Index X : Type*} (indices : Finset Index)
    (operators : Index → Definition57LinearOperator X)
    (f : Definition57Function X) (z : X) :
    definition57FiniteLinearOperatorSum indices operators f z =
      ∑ index ∈ indices, operators index f z := by
  simp [definition57FiniteLinearOperatorSum]

/-- Left composition distributes over an explicit finite operator sum.
This is the finite algebra used when an equation-(5.6) expansion acts first
and the retained operator acts afterwards. -/
theorem definition57LinearOperator_comp_finiteLinearOperatorSum
    {Index X : Type*} (left : Definition57LinearOperator X)
    (indices : Finset Index)
    (operators : Index → Definition57LinearOperator X) :
    left.comp (definition57FiniteLinearOperatorSum indices operators) =
      definition57FiniteLinearOperatorSum indices
        (fun index ↦ left.comp (operators index)) := by
  apply LinearMap.ext
  intro f
  funext z
  simp [definition57FiniteLinearOperatorSum]

/-- Real scalar multiplication distributes over an explicit finite operator
sum. -/
theorem definition57_smul_finiteLinearOperatorSum
    {Index X : Type*} (scalar : ℝ) (indices : Finset Index)
    (operators : Index → Definition57LinearOperator X) :
    scalar • definition57FiniteLinearOperatorSum indices operators =
      definition57FiniteLinearOperatorSum indices
        (fun index ↦ scalar • operators index) := by
  apply LinearMap.ext
  intro f
  funext z
  simp [definition57FiniteLinearOperatorSum, Finset.smul_sum]

/-! ## Sums supplied by a duplicate-free finite enumeration -/

/-- The finite sum of an `I`-indexed operator family using every member of a
duplicate-free finite enumeration exactly once. -/
def definition55FiniteEnumerationLinearOperatorSum
    {Index X : Type*} (enumeration : Definition55FiniteEnumeration Index)
    (operators : Index → Definition57LinearOperator X) :
    Definition57LinearOperator X :=
  ∑ index : Fin enumeration.card, operators (enumeration.equiv index)

@[simp]
theorem definition55FiniteEnumerationLinearOperatorSum_apply
    {Index X : Type*} (enumeration : Definition55FiniteEnumeration Index)
    (operators : Index → Definition57LinearOperator X)
    (f : Definition57Function X) (z : X) :
    definition55FiniteEnumerationLinearOperatorSum
        enumeration operators f z =
      ∑ index : Fin enumeration.card,
        operators (enumeration.equiv index) f z := by
  simp [definition55FiniteEnumerationLinearOperatorSum]

/-- Left composition distributes over the finite sum supplied by an exact
enumeration.  This is a finite corollary, not an interchange with `tsum`. -/
theorem definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum
    {Index X : Type*} (left : Definition57LinearOperator X)
    (enumeration : Definition55FiniteEnumeration Index)
    (operators : Index → Definition57LinearOperator X) :
    left.comp
        (definition55FiniteEnumerationLinearOperatorSum
          enumeration operators) =
      definition55FiniteEnumerationLinearOperatorSum enumeration
        (fun index ↦ left.comp (operators index)) := by
  apply LinearMap.ext
  intro f
  funext z
  simp [definition55FiniteEnumerationLinearOperatorSum]

/-- A finite enumeration automatically supplies the pointwise summability
needed by `definition57LinearOperatorSeries`; no analytic convergence premise
is required for this finite family. -/
theorem definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    {Index X : Type*} (enumeration : Definition55FiniteEnumeration Index)
    (operators : Index → Definition57LinearOperator X) :
    Definition57PointwiseSummableLinearOperatorFamily operators := by
  intro f z
  apply enumeration.equiv.summable_iff.mp
  exact Summable.of_finite

/-- The operator sum over a finite enumeration is exactly the pointwise
`tsum` operator over its target type.  The summability proof on the right is
the one derived automatically from the enumeration. -/
theorem definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
    {Index X : Type*} (enumeration : Definition55FiniteEnumeration Index)
    (operators : Index → Definition57LinearOperator X) :
    definition55FiniteEnumerationLinearOperatorSum enumeration operators =
      definition57LinearOperatorSeries operators
        (definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
          enumeration operators) := by
  apply LinearMap.ext
  intro f
  funext z
  rw [definition55FiniteEnumerationLinearOperatorSum_apply,
    definition57LinearOperatorSeries_apply]
  simpa using enumeration.equiv.tsum_eq
    (fun index ↦ operators index f z)

end

end Boltzmann.HardSphere
