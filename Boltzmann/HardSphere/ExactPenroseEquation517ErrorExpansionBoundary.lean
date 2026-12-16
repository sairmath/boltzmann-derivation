module

public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementExpansionBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation517FiniteComposition

/-!
# Conditional error expansion boundary toward equation (5.17)

For every retained error representative, the branch-neutral complementary
equation-(5.6) boundary gives a finite enumeration of discarded complements
and identifies their discarded-block sum with the physical complementary
flow.  This file adds the actual error pair terms and the pointwise operator
domination denoted by `O₁` in Definition 1.6(7).

The finite enumeration supplies convergence of both the actual and majorant
families.  Termwise `O₁` domination then lifts to their pointwise operator
series, while finite left-composition identifies the majorant series with
the supplied unsigned retained block composed after the physical complement
flow.

All physical identifications remain fields of the boundary.  In particular,
this file proves neither positivity of the unsigned block nor the complete
physical equation (5.17).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Conditional data for the error branch -/

/-- Per-retained complementary equation-(5.6) data and termwise error
domination for the exact `F_Lambda^err` branch.

The truncation realization has caps definitionally equal to
`parameters.Lambda` and `parameters.Gamma`; a boundary with mismatched caps
cannot be formed.  The supplied `unsignedBlock retained` represents the
operator written `|(S o 1)_M|` in the paper, but that physical identification
is not derived here. -/
structure Definition510Equation517ErrorComplementExpansionBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (unsignedBlock : Definition510Equation517ErrorRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N)) where
  complementEquation56 : ∀ retained :
      Definition510Equation517ErrorRetainedIndex N ell s parameters,
    Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained.1
  termwiseO1 : ∀ retained discarded,
    Definition16OperatorO1
      (definition510Equation517ErrorComplementOperators
        pairOperators retained discarded)
      ((unsignedBlock retained).comp
        ((complementEquation56 retained).discardedBlock discarded))

namespace Definition510Equation517ErrorComplementExpansionBoundary

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {unsignedBlock : Definition510Equation517ErrorRetainedIndex
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {pairOperators : Definition510Equation526ErrorPairIndex
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}

/-- The exact majorant family over discarded complements above one retained
error representative.  The discarded block acts first, followed by the
supplied unsigned retained block. -/
def majorantComplementOperators
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition510Equation517DiscardedComplementFiber
        N ell parameters retained.1 →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun discarded ↦ (unsignedBlock retained).comp
    ((boundary.complementEquation56 retained).discardedBlock discarded)

/-- Finiteness of the exact complement enumeration makes the actual error
operator family pointwise summable.  No estimate is needed for this finite
convergence statement. -/
theorem actualComplementPointwiseSummable
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517ErrorComplementOperators
        pairOperators retained) :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    (boundary.complementEquation56 retained).enumeration
    (definition510Equation517ErrorComplementOperators
      pairOperators retained)

/-- The same finite enumeration makes the composed majorant family
pointwise summable. -/
theorem majorantComplementPointwiseSummable
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (boundary.majorantComplementOperators retained) :=
  definition55FiniteEnumeration_pointwiseSummableLinearOperatorFamily
    (boundary.complementEquation56 retained).enumeration
    (boundary.majorantComplementOperators retained)

/-- The retained actual-error operator is the pointwise operator series over
all exact discarded complements.  Its convergence is supplied solely by the
finite complement enumeration. -/
def retainedActualErrorOperator
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57LinearOperatorSeries
    (definition510Equation517ErrorComplementOperators
      pairOperators retained)
    (boundary.actualComplementPointwiseSummable retained)

/-- The retained actual-error operator is equivalently the literal finite
sum over the supplied duplicate-free complement enumeration. -/
theorem retainedActualErrorOperator_eq_finiteEnumerationSum
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    boundary.retainedActualErrorOperator retained =
      definition55FiniteEnumerationLinearOperatorSum
        (boundary.complementEquation56 retained).enumeration
        (definition510Equation517ErrorComplementOperators
          pairOperators retained) := by
  exact
    (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
      (boundary.complementEquation56 retained).enumeration
      (definition510Equation517ErrorComplementOperators
        pairOperators retained)).symm

/-- The physical majorant has the exact order printed in the error term:
the complementary truncated flow acts first, followed by the supplied
unsigned retained block. -/
def physicalMajorant
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (unsignedBlock retained).comp
    (definition510Equation517ComplementFlowLinearOperator
      truncated retained.1 time
        (boundary.complementEquation56 retained).complementFlowSummable)

/-- The pointwise majorant series is the physical majorant.  The proof first
turns the series into the exact finite-enumeration sum, distributes the fixed
left composition over that finite sum, and finally uses the supplied finite
equation-(5.6) identity.  No infinite-sum composition rule is used. -/
theorem majorantOperatorSeries_eq_physicalMajorant
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    definition57LinearOperatorSeries
        (boundary.majorantComplementOperators retained)
        (boundary.majorantComplementPointwiseSummable retained) =
      boundary.physicalMajorant retained := by
  let equation56 := boundary.complementEquation56 retained
  calc
    definition57LinearOperatorSeries
        (boundary.majorantComplementOperators retained)
        (boundary.majorantComplementPointwiseSummable retained) =
        definition55FiniteEnumerationLinearOperatorSum
          equation56.enumeration
          (boundary.majorantComplementOperators retained) :=
      (definition55FiniteEnumerationLinearOperatorSum_eq_linearOperatorSeries
        equation56.enumeration
        (boundary.majorantComplementOperators retained)).symm
    _ = (unsignedBlock retained).comp
          (definition55FiniteEnumerationLinearOperatorSum
            equation56.enumeration equation56.discardedBlock) := by
      rw [definition57LinearOperator_comp_finiteEnumerationLinearOperatorSum]
      rfl
    _ = boundary.physicalMajorant retained := by
      apply congrArg (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
          (unsignedBlock retained).comp operator)
      simpa [definition55FiniteEnumerationLinearOperatorSum,
        equation56] using equation56.equation56.symm

/-- Termwise Definition-1.6(7) domination lifts to the retained actual-error
operator.  The majorant is then identified, by finite equation-(5.6)
composition, with the supplied unsigned block followed by the physical
complement flow.

This is only the pointwise operator lifting of `O₁`; it asserts neither
positivity nor a global retained-family error estimate. -/
theorem retainedActualErrorOperator_O1_physicalMajorant
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition16OperatorO1
      (boundary.retainedActualErrorOperator retained)
      (boundary.physicalMajorant retained) := by
  have seriesO1 := definition16OperatorO1_linearOperatorSeries
    (definition510Equation517ErrorComplementOperators
      pairOperators retained)
    (boundary.majorantComplementOperators retained)
    (fun discarded ↦ boundary.termwiseO1 retained discarded)
    (boundary.actualComplementPointwiseSummable retained)
    (boundary.majorantComplementPointwiseSummable retained)
  rw [boundary.majorantOperatorSeries_eq_physicalMajorant retained]
    at seriesO1
  exact seriesO1

/-- The actual retained-error operator is exactly the complementary fiber
series required by the retained-only error-collapse API.  This construction
does not need a separate convergence or Fubini premise because the collapse
boundary records only the pointwise inner `tsum` identity. -/
theorem toErrorFiberCollapseBoundary
    (boundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock pairOperators) :
    Definition510Equation517ErrorFiberCollapseBoundary
      pairOperators boundary.retainedActualErrorOperator where
  complementaryTsum_eq _ _ _ := rfl

end Definition510Equation517ErrorComplementExpansionBoundary

end

end Boltzmann.HardSphere
