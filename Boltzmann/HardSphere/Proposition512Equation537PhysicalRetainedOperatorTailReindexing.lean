module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers

/-!
# Retained physical operator series over Definition-5.11 tail fibers

The strict physical retained quotient remembers the complete ambient label
placement.  Equation (5.37) instead first fixes a Definition-5.11 class and
then records which non-root labels occupy the ambient tail.  This file
combines the two already proved quotient equivalences into exact reindexing
theorems for genuinely summable retained operator series.

Both the regular and exact-error branches retain the honest residual
placement fiber.  No cardinality, covariance, or term-constancy claim is
used, and no value is assigned to an empty fiber.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

/-- Reindex a convergent regular retained-operator series first by its
Definition-5.11 class, then by the physical non-root tail subset, and finally
by the genuine residual placement fiber. -/
theorem
    definition537_physicalRegularRetainedOperatorSeries_eq_definition511TailSigma
    {n ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalRegularRetainedClass
        (s + n) ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries retainedOperators
        retainedPointwiseSummable f z =
      ∑' definition511Class : Definition511F parameters ell s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
            retainedOperators placement.1.1 f z := by
  rw [definition510Equation517Physical_regularRetainedOperatorSeries_eq_definition511Sigma]
  apply tsum_congr
  intro definition511Class
  simpa only
      [definition510Equation517PhysicalRegularRetainedDefinition511FiberOperators]
    using definition537_tsum_regularDefinition511Fiber_eq_tailSigma
      definition511Class
      (fun fiber ↦ retainedOperators fiber.1 f z)
      (definition510Equation517Physical_regularRetainedDefinition511FiberPointwiseSummable
        retainedOperators retainedPointwiseSummable definition511Class f z)

/-- The corresponding exact reindexing for the genuine strict physical
exact-error retained operator series. -/
theorem
    definition537_physicalErrorRetainedOperatorSeries_eq_definition511TailSigma
    {n ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (retainedOperators :
      Definition510Equation517PhysicalErrorRetainedClass
        (s + n) ell s parameters → Definition57LinearOperator X)
    (retainedPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily retainedOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries retainedOperators
        retainedPointwiseSummable f z =
      ∑' definition511Class : Definition511FError parameters ell s,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
            retainedOperators placement.1.1 f z := by
  rw [definition510Equation517Physical_errorRetainedOperatorSeries_eq_definition511Sigma]
  apply tsum_congr
  intro definition511Class
  simpa only
      [definition510Equation517PhysicalErrorRetainedDefinition511FiberOperators]
    using definition537_tsum_errorDefinition511Fiber_eq_tailSigma
      definition511Class
      (fun fiber ↦ retainedOperators fiber.1 f z)
      (definition510Equation517Physical_errorRetainedDefinition511FiberPointwiseSummable
        retainedOperators retainedPointwiseSummable definition511Class f z)

end

end Boltzmann.HardSphere
