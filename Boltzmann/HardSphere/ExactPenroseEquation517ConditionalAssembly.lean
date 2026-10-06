module

public import Boltzmann.HardSphere.ExactPenroseEquation517ErrorExpansionBoundary

/-!
# Conditional physical assembly toward equation (5.17)

This file assembles the exact source-to-retained carrier theorem with the
cap-locked regular and error complementary-expansion boundaries.  Starting
from pointwise summability of the source family, it derives summability of
the equation-(5.26) pair family, both regular/error pair branches, and both
physical retained families.  The resulting right-hand side is literally the
series of the supplied regular Penrose block followed by the physical
complement flow, plus the series of retained actual-error operators.

This remains a conditional assembly, not Proposition 5.10.  In particular,
the source and pair operator families, their compatibility under the
equations-(5.25)/(5.26) equivalence, the regular Penrose blocks, the unsigned
error blocks, every localized complementary equation-(5.6) boundary, every
regular pair factorization, and every error domination witness still require
physical instantiation.  No declaration below constructs those inputs.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## Summability derived from the source series -/

/-- Pointwise summability of the equation-(5.26) pair family, derived from
source summability and exact term compatibility. -/
theorem definition510Equation517_conditionalPairPointwiseSummable
    {d N ell s : ℕ}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators :=
  definition510Equation517_pairPointwiseSummable
    equation525 equation526 sourceOperators pairOperators compatible
      sourcePointwiseSummable

/-- Pointwise summability of the exact regular pair branch, with no new
analytic premise beyond source summability. -/
theorem definition510Equation517_conditionalRegularPairPointwiseSummable
    {d N ell s : ℕ}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun regular : Definition510Equation526RegularPairIndex
        N ell s parameters ↦ pairOperators regular.1) :=
  definition510Equation517_regularPointwiseSummable pairOperators
    (definition510Equation517_conditionalPairPointwiseSummable
      equation525 equation526 sourceOperators pairOperators compatible
        sourcePointwiseSummable)

/-- Pointwise summability of the exact error pair branch, likewise derived
from the source series. -/
theorem definition510Equation517_conditionalErrorPairPointwiseSummable
    {d N ell s : ℕ}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun error : Definition510Equation526ErrorPairIndex
        N ell s parameters ↦ pairOperators error.1) :=
  definition510Equation517_errorPointwiseSummable pairOperators
    (definition510Equation517_conditionalPairPointwiseSummable
      equation525 equation526 sourceOperators pairOperators compatible
        sourcePointwiseSummable)

/-! ## Summability of the two physical retained families -/

/-- The regular physical retained family is pointwise summable.  This is
derived from source summability through the regular pair branch and the
regular localized equation-(5.6) collapse boundary. -/
theorem definition510Equation517_conditionalRegularRetainedPointwiseSummable
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {time : ℝ≥0}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (penroseBlock : Definition510Equation517RegularRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (regularBoundary :
      Definition510Equation517RegularComplementExpansionBoundary
        truncated time penroseBlock (fun regular ↦ pairOperators regular.1)) :
    Definition57PointwiseSummableLinearOperatorFamily
      regularBoundary.physicalRetainedOperator :=
  regularBoundary.toRegularFiberCollapseBoundary.retainedPointwiseSummable
    (definition510Equation517_conditionalRegularPairPointwiseSummable
      equation525 equation526 sourceOperators pairOperators compatible
        sourcePointwiseSummable)

/-- The retained actual-error family is pointwise summable, derived from
source summability through the exact error branch and its finite complement
collapse. -/
theorem definition510Equation517_conditionalErrorRetainedPointwiseSummable
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {time : ℝ≥0}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (unsignedBlock : Definition510Equation517ErrorRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (errorBoundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock (fun error ↦ pairOperators error.1)) :
    Definition57PointwiseSummableLinearOperatorFamily
      errorBoundary.retainedActualErrorOperator :=
  errorBoundary.toErrorFiberCollapseBoundary.retainedPointwiseSummable
    (definition510Equation517_conditionalErrorPairPointwiseSummable
      equation525 equation526 sourceOperators pairOperators compatible
        sourcePointwiseSummable)

/-! ## Conditional assembly and retained error domination -/

/-- Conditional physical retained-only assembly toward equation (5.17).

The right-hand side has exactly the two retained-only families requested by
the paper: `regularBoundary.physicalRetainedOperator` and
`errorBoundary.retainedActualErrorOperator`.  Every convergence proof for
those families is derived from `sourcePointwiseSummable`.

This is not the full or unconditional Proposition 5.10 theorem: the source
and pair terms, Penrose and unsigned blocks, global carrier bijections,
localized equation-(5.6) data, pair factorization, and error domination are
all explicit inputs. -/
theorem definition510Equation517_conditionalPhysicalRetainedAssembly
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {time : ℝ≥0}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (penroseBlock : Definition510Equation517RegularRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (unsignedBlock : Definition510Equation517ErrorRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (regularBoundary :
      Definition510Equation517RegularComplementExpansionBoundary
        truncated time penroseBlock (fun regular ↦ pairOperators regular.1))
    (errorBoundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock (fun error ↦ pairOperators error.1)) :
    definition57LinearOperatorSeries
        sourceOperators sourcePointwiseSummable =
      definition57LinearOperatorSeries
          regularBoundary.physicalRetainedOperator
          (definition510Equation517_conditionalRegularRetainedPointwiseSummable
            equation525 equation526 sourceOperators pairOperators compatible
              sourcePointwiseSummable penroseBlock regularBoundary) +
        definition57LinearOperatorSeries
          errorBoundary.retainedActualErrorOperator
          (definition510Equation517_conditionalErrorRetainedPointwiseSummable
            equation525 equation526 sourceOperators pairOperators compatible
              sourcePointwiseSummable unsignedBlock errorBoundary) := by
  exact definition510Equation517_sourceOperatorSeries_eq_retainedRegular_add_error
    equation525 equation526 sourceOperators pairOperators compatible
      sourcePointwiseSummable regularBoundary.physicalRetainedOperator
      errorBoundary.retainedActualErrorOperator
      regularBoundary.toRegularFiberCollapseBoundary
      errorBoundary.toErrorFiberCollapseBoundary

/-- The exact paper-time specialization of the conditional retained-only
assembly.  This removes no physical boundary data; it only fixes the general
time parameter above to the printed terminal layer time `tau`. -/
theorem definition510Equation517_conditionalPhysicalRetainedAssembly_atTau
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (penroseBlock : Definition510Equation517RegularRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (unsignedBlock : Definition510Equation517ErrorRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (regularBoundary :
      Definition510Equation517RegularComplementExpansionBoundary
        truncated tau penroseBlock (fun regular ↦ pairOperators regular.1))
    (errorBoundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated tau unsignedBlock (fun error ↦ pairOperators error.1)) :
    definition57LinearOperatorSeries
        sourceOperators sourcePointwiseSummable =
      definition57LinearOperatorSeries
          regularBoundary.physicalRetainedOperator
          (definition510Equation517_conditionalRegularRetainedPointwiseSummable
            equation525 equation526 sourceOperators pairOperators compatible
              sourcePointwiseSummable penroseBlock regularBoundary) +
        definition57LinearOperatorSeries
          errorBoundary.retainedActualErrorOperator
          (definition510Equation517_conditionalErrorRetainedPointwiseSummable
            equation525 equation526 sourceOperators pairOperators compatible
              sourcePointwiseSummable unsignedBlock errorBoundary) := by
  exact definition510Equation517_conditionalPhysicalRetainedAssembly
    (time := tau) equation525 equation526 sourceOperators pairOperators
      compatible sourcePointwiseSummable penroseBlock unsignedBlock
      regularBoundary errorBoundary

/-- The complete retained actual-error series is `O_1` of the complete
physical-majorant series.  The actual-error convergence is derived from the
source series; the only additional analytic input is pointwise summability
of the retained physical-majorant family.  Per-retained domination is the
exact theorem supplied by the error expansion boundary.

This is an additional global consequence of the pointwise linear-operator
lifting of scalar Definition 1.6(7), not a definitional restatement of the
paper's termwise `O_1(majorant_M)` notation and not an unconditional physical
error estimate.  The assembly theorem above deliberately retains the actual
error operators, while per-retained `O_1` remains separately available. -/
theorem definition510Equation517_conditionalRetainedErrorSeries_O1
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {time : ℝ≥0}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (unsignedBlock : Definition510Equation517ErrorRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (errorBoundary : Definition510Equation517ErrorComplementExpansionBoundary
      truncated time unsignedBlock (fun error ↦ pairOperators error.1))
    (majorantPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily
        errorBoundary.physicalMajorant) :
    Definition16OperatorO1
      (definition57LinearOperatorSeries
        errorBoundary.retainedActualErrorOperator
        (definition510Equation517_conditionalErrorRetainedPointwiseSummable
          equation525 equation526 sourceOperators pairOperators compatible
            sourcePointwiseSummable unsignedBlock errorBoundary))
      (definition57LinearOperatorSeries
        errorBoundary.physicalMajorant majorantPointwiseSummable) :=
  definition510Equation517_retainedErrorSeries_O1
    errorBoundary.retainedActualErrorOperator errorBoundary.physicalMajorant
    (fun retained ↦
      errorBoundary.retainedActualErrorOperator_O1_physicalMajorant retained)
    (definition510Equation517_conditionalErrorRetainedPointwiseSummable
      equation525 equation526 sourceOperators pairOperators compatible
        sourcePointwiseSummable unsignedBlock errorBoundary)
    majorantPointwiseSummable

end

end Boltzmann.HardSphere
