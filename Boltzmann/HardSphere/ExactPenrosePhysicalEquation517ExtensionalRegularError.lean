module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ExtensionalSeries
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RegularError

/-!
# Paper-facing physical regular/error operator split

This file combines the paper-facing structural equation-(5.25) source
quotient with the multiplicity-free regular/error split of strict physical
equation-(5.26) pair classes.  It is the corrected carrier-level operator
series shape preceding the complement-fiber collapse in Proposition 5.10.

Both bijection boundaries, operator compatibility, and source pointwise
summability remain explicit.  Concrete Penrose/error operators and the later
Definition-3.3 averaging are not constructed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- The paper-facing structural source operator series is conditionally equal
to the regular plus error strict physical pair-class series. -/
theorem
    definition510Equation517PhysicalExtensional_sourceOperatorSeries_eq_pairRegular_add_pairError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators :
      Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
        sourceOperators createdOperators)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassOperatorCompatibility
        createdOperators pairOperators)
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    definition57LinearOperatorSeries sourceOperators sourceSummable =
      definition57LinearOperatorSeries
          (fun regular : Definition510Equation526PhysicalRegularPairClass
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517Physical_regularPointwiseSummable
            pairOperators
            (definition510Equation517PhysicalExtensional_pairPointwiseSummable
              equation525 equation526 sourceOperators createdOperators
              pairOperators equation525Compatible equation526Compatible
              sourceSummable)) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526PhysicalErrorPairClass
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517Physical_errorPointwiseSummable
            pairOperators
            (definition510Equation517PhysicalExtensional_pairPointwiseSummable
              equation525 equation526 sourceOperators createdOperators
              pairOperators equation525Compatible equation526Compatible
              sourceSummable)) := by
  let pairSummable :=
    definition510Equation517PhysicalExtensional_pairPointwiseSummable
      equation525 equation526 sourceOperators createdOperators pairOperators
      equation525Compatible equation526Compatible sourceSummable
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable =
        definition57LinearOperatorSeries pairOperators pairSummable :=
      definition510Equation517PhysicalExtensional_reindexedOperatorSeries
        equation525 equation526 sourceOperators createdOperators pairOperators
        equation525Compatible equation526Compatible sourceSummable
    _ = definition57LinearOperatorSeries
          (fun regular : Definition510Equation526PhysicalRegularPairClass
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517Physical_regularPointwiseSummable
            pairOperators pairSummable) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526PhysicalErrorPairClass
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517Physical_errorPointwiseSummable
            pairOperators pairSummable) :=
      definition510Equation517Physical_pairOperatorSeries_eq_regular_add_error
        pairOperators pairSummable

end

end Boltzmann.HardSphere
