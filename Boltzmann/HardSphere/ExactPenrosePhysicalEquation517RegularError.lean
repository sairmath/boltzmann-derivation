module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517Series
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RegularError

/-!
# Physical regular/error operator split toward equation (5.17)

After the corrected strict physical source-to-pair operator reindexing, the
pair quotient splits multiplicity-freely into its regular and error class
branches.  This file lifts the scalar summability split to pointwise-summable
Definition-5.7 linear-operator families and proves the corresponding operator
series identity.

The result is still conditional on both physical bijection boundaries, the
two operator compatibility statements, and source pointwise summability.  It
does not construct the concrete Penrose/error operator terms, collapse the
discarded complement fiber, or pass to Definition-3.3 classes.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Pointwise summability of the two branches -/

/-- Pointwise summability of the regular strict physical pair-class branch. -/
theorem definition510Equation517Physical_regularPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun regular : Definition510Equation526PhysicalRegularPairClass
        N ell s parameters ↦ pairOperators regular.1) := by
  intro f z
  exact
    ((definition510Equation526Physical_pairSummable_iff_regular_error
      (fun pairClass ↦ pairOperators pairClass f z)).mp
        (pairSummable f z)).1

/-- Pointwise summability of the error strict physical pair-class branch. -/
theorem definition510Equation517Physical_errorPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun error : Definition510Equation526PhysicalErrorPairClass
        N ell s parameters ↦ pairOperators error.1) := by
  intro f z
  exact
    ((definition510Equation526Physical_pairSummable_iff_regular_error
      (fun pairClass ↦ pairOperators pairClass f z)).mp
        (pairSummable f z)).2

/-! ## Operator-series splitting -/

/-- Exact multiplicity-free regular/error split of the strict physical pair
operator series. -/
theorem
    definition510Equation517Physical_pairOperatorSeries_eq_regular_add_error
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    definition57LinearOperatorSeries pairOperators pairSummable =
      definition57LinearOperatorSeries
          (fun regular : Definition510Equation526PhysicalRegularPairClass
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517Physical_regularPointwiseSummable
            pairOperators pairSummable) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526PhysicalErrorPairClass
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517Physical_errorPointwiseSummable
            pairOperators pairSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  exact definition510Equation526Physical_tsum_eq_regular_add_error
    (fun pairClass ↦ pairOperators pairClass f z) (pairSummable f z)

/-- The corrected strict physical source operator series is the sum of the
regular and error physical pair-class branches.  Concrete identification of
the displayed operators remains an explicit later obligation. -/
theorem
    definition510Equation517Physical_sourceOperatorSeries_eq_pairRegular_add_pairError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceOperators : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (createdOperators : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PhysicalPairClass
      N ell s parameters → Definition57LinearOperator X)
    (equation525Compatible :
      Definition510Equation525PhysicalClassOperatorCompatibility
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
            (definition510Equation517Physical_pairPointwiseSummable
              equation525 equation526 sourceOperators createdOperators
              pairOperators equation525Compatible equation526Compatible
              sourceSummable)) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526PhysicalErrorPairClass
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517Physical_errorPointwiseSummable
            pairOperators
            (definition510Equation517Physical_pairPointwiseSummable
              equation525 equation526 sourceOperators createdOperators
              pairOperators equation525Compatible equation526Compatible
              sourceSummable)) := by
  let pairSummable :=
    definition510Equation517Physical_pairPointwiseSummable
      equation525 equation526 sourceOperators createdOperators pairOperators
      equation525Compatible equation526Compatible sourceSummable
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable =
        definition57LinearOperatorSeries pairOperators pairSummable :=
      definition510Equation517Physical_reindexedOperatorSeries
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
