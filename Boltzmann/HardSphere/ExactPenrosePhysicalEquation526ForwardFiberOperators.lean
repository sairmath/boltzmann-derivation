module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardOperatorSums

/-!
# Unconditional fiber operators for physical equation (5.26)

The scalar forward-fiber API pushes a summable created-class term to the
broad printed pair carrier without assuming injectivity or surjectivity of
the physical equation-(5.26) forward map.  This file lifts that construction
to pointwise-summable families of Definition-5.7 linear operators.

The operator at one pair class is the pointwise series over its actual
created-class fiber.  It therefore retains every fiber multiplicity and is
zero away from the realized image.  The complete created-operator series is
exactly the series of these fiber operators.  No independently specified
printed-pair operator, forward injectivity, off-range hypothesis, or broad
pair coverage is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {X : Type*}

/-- Restricting a pointwise-summable created operator family to one forward
fiber preserves pointwise summability. -/
private theorem definition510Equation526PhysicalForwardFiberOperatorPointwiseSummable
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun createdClass : Definition510Equation526PhysicalForwardFiber
          two_le_Lambda pairClass ↦
        createdOperators createdClass.1) := by
  intro f z
  exact (createdSummable f z).subtype _

/-- Sum the created operators in the actual equation-(5.26) forward fiber.
This retains multiplicity and is zero away from the realized image. -/
def definition510Equation526PhysicalForwardFiberOperator
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Definition57LinearOperator X :=
  definition57LinearOperatorSeries
    (fun createdClass : Definition510Equation526PhysicalForwardFiber
        two_le_Lambda pairClass ↦
      createdOperators createdClass.1)
    (definition510Equation526PhysicalForwardFiberOperatorPointwiseSummable
      two_le_Lambda createdOperators createdSummable pairClass)

@[simp]
theorem definition510Equation526PhysicalForwardFiberOperator_apply
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters)
    (f : Definition57Function X) (z : X) :
    definition510Equation526PhysicalForwardFiberOperator
        two_le_Lambda createdOperators createdSummable pairClass f z =
      definition510Equation526PhysicalForwardFiberTerm
        two_le_Lambda (fun createdClass ↦ createdOperators createdClass f z)
          pairClass :=
  rfl

/-- The complete pair-indexed fiber-operator family is pointwise summable. -/
theorem definition510Equation526PhysicalForwardFiberOperatorsPointwiseSummable
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation526PhysicalForwardFiberOperator
        two_le_Lambda createdOperators createdSummable) := by
  intro f z
  simpa only
      [definition510Equation526PhysicalForwardFiberOperator_apply] using
    (definition510Equation526PhysicalForwardFiberTerm_summable_and_tsum_eq
      two_le_Lambda (fun createdClass ↦ createdOperators createdClass f z)
        (createdSummable f z)).1

/-- Unconditional operator-series pushforward through equation (5.26). -/
theorem definition510Equation526PhysicalForwardFiberOperatorSeries_eq
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdSummable :
      Definition57PointwiseSummableLinearOperatorFamily createdOperators) :
    definition57LinearOperatorSeries createdOperators createdSummable =
      definition57LinearOperatorSeries
        (definition510Equation526PhysicalForwardFiberOperator
          two_le_Lambda createdOperators createdSummable)
        (definition510Equation526PhysicalForwardFiberOperatorsPointwiseSummable
          two_le_Lambda createdOperators createdSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  simpa only
      [definition57LinearOperatorSeries_apply,
        definition510Equation526PhysicalForwardFiberOperator_apply] using
    (definition510Equation526PhysicalForwardFiberTerm_summable_and_tsum_eq
      two_le_Lambda (fun createdClass ↦ createdOperators createdClass f z)
        (createdSummable f z)).2

end

end Boltzmann.HardSphere
