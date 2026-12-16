module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers

/-!
# Strict physical actual-error operator for equation (5.17)

The exact-error branch of equation (5.17) is indexed here only by the strict
physical retained quotient.  For one retained class, its actual-error
operator is the pointwise sum over the genuine quotient-level fiber of strict
physical error-pair classes.  Thus every discarded complement, including its
quotient multiplicity, is retained and no raw representative is chosen.

This is the actual `F_Lambda^err` branch of equation (5.17).  It is not the
signed equation-(5.32) auxiliary term.  Inner and outer summability are both
derived from pointwise summability of the full strict physical error-pair
family; no additional analytic or fiber-collapse boundary is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## The retained actual-error operator -/

/-- The actual-error operator at one strict physical retained error class.
It is the pointwise linear-operator series over the genuine discarded-
complement fiber of strict physical error-pair classes. -/
def definition510Equation517PhysicalRetainedActualErrorOperator
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition57LinearOperator X :=
  definition57LinearOperatorSeries
    (definition510Equation517PhysicalErrorComplementOperators
      pairOperators retained)
    (definition510Equation517Physical_errorComplementPointwiseSummable
      pairOperators pairPointwiseSummable retained)

/-- Applying the retained actual-error operator is exactly summation over its
strict quotient-level discarded-complement fiber. -/
@[simp]
theorem definition510Equation517PhysicalRetainedActualErrorOperator_apply
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (f : Definition57Function X) (z : X) :
    definition510Equation517PhysicalRetainedActualErrorOperator
        pairOperators pairPointwiseSummable retained f z =
      ∑' fiber :
          Definition510Equation517PhysicalErrorDiscardedComplementFiber
            retained,
        definition510Equation517PhysicalErrorComplementOperators
          pairOperators retained fiber f z :=
  rfl

/-- The inner strict physical complement family sums to the retained
actual-error value.  Its convergence is inherited from the full error-pair
family and is not an independent premise. -/
theorem definition510Equation517PhysicalRetainedActualErrorOperator_hasSum
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (f : Definition57Function X) (z : X) :
    HasSum
        (fun fiber :
            Definition510Equation517PhysicalErrorDiscardedComplementFiber
              retained ↦
          definition510Equation517PhysicalErrorComplementOperators
            pairOperators retained fiber f z)
        (definition510Equation517PhysicalRetainedActualErrorOperator
          pairOperators pairPointwiseSummable retained f z) := by
  exact
    (definition510Equation517Physical_errorComplementPointwiseSummable
      pairOperators pairPointwiseSummable retained f z).hasSum

/-! ## Outer summability and exact complement-fiber collapse -/

/-- The retained actual-error family is pointwise summable.  This follows
directly from `Summable.sigma` for the canonical strict pair-to-fiber
equivalence, with no new summability assumption. -/
theorem
    definition510Equation517Physical_retainedActualErrorPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517PhysicalRetainedActualErrorOperator
        pairOperators pairPointwiseSummable) := by
  intro f z
  exact
    (definition510Equation517Physical_errorSigmaPointwiseSummable
      pairOperators pairPointwiseSummable f z).sigma

/-- The full strict physical error-pair operator series is exactly the
operator series of retained actual-error operators.  This is the canonical
complement-fiber collapse: it uses only quotient equivalences and therefore
preserves every quotient multiplicity without choosing representatives. -/
theorem
    definition510Equation517Physical_errorPairOperatorSeries_eq_retainedActualError
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalErrorPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    definition57LinearOperatorSeries pairOperators pairPointwiseSummable =
      definition57LinearOperatorSeries
        (definition510Equation517PhysicalRetainedActualErrorOperator
          pairOperators pairPointwiseSummable)
        (definition510Equation517Physical_retainedActualErrorPointwiseSummable
          pairOperators pairPointwiseSummable) := by
  ext f z
  exact definition510Equation517Physical_errorPairOperatorSeries_eq_sigma
    pairOperators pairPointwiseSummable f z

end

end Boltzmann.HardSphere
