import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ActualError
import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525FullSourceReindexing
import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardFiberOperators
import Boltzmann.HardSphere.Proposition512Equation536GrandCanonicalFullFlow

/-!
# The strict physical equation-(5.17) source in equation (5.36)

For one ambient particle number `N`, this file keeps the complete physical
equation-(5.25) source operator on the paper-facing structural quotient.  The
equation-(5.25) equivalence first transports that concrete family to created
classes.  Unconditional forward-fiber summation then pushes it to strict
physical pair classes without an equation-(5.26) bijection.  Consequently,
pair convergence, the regular/error split, and the collapse of the error
branch over retained classes are theorems rather than additional assumptions.

The sole source-expansion field below is deliberately specialized to the
previous-layer signed density used in equation (5.35).  The current full-flow
API has a summability proof for that density, not a universally summable
linear operator on every real-valued function.  Stating an operator equality
for arbitrary inputs would therefore be stronger than the available source.

This module does not construct the equation-(5.25) geometric realizations or
its extensional bijection boundary.  They remain explicit data.  It also does
not identify the forward-fiber operator with an independently specified
printed-pair formula, identify the regular retained branch with the paper's
Penrose block followed by complementary flow, or identify the retained error
operator with an equation-(5.32) majorant.  Those are separate physical
factorization, `O1`, and coordinate-locality layers.
-/

namespace Boltzmann.HardSphere

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## One fixed ambient source -/

/-- The geometric equation-(5.25) data at one ambient particle number.
Keeping this finite bundle separate prevents the later analytic boundary
from repeating a large dependent source-operator expression. -/
structure Definition536Equation517PhysicalAmbientSourceCore
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) (s_le_N : s ≤ N) where
  two_le_Lambda :
    2 ≤ (parameters.definition57ParametersAt i).Lambda
  equation525 :
    Definition510Equation525PhysicalExtensionalBijectionBoundary
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N
  createdRealizations :
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) →
      Definition510Equation525PhysicalCreatedOperatorRealization
        d parameters.epsilon parameters.tau target
  allowedBoundaries :
    (source : Definition510Equation525PhysicalSourceRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N) →
      Definition510Equation525PhysicalSourceAllowedBoundary
        (family.truncated N) source
  natural :
    Definition510Equation525PhysicalFullSourceDataNatural
      (family.truncated N) two_le_Lambda createdRealizations
        allowedBoundaries

namespace Definition536Equation517PhysicalAmbientSourceCore

/-- The complete concrete equation-(5.25) source family carried by the
geometric source bundle. -/
def sourceOperators
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (core : Definition536Equation517PhysicalAmbientSourceCore
      data i family N s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalFullExtensionalSourceClassOperator
    (family.truncated N) core.two_le_Lambda core.createdRealizations
      core.allowedBoundaries core.natural

end Definition536Equation517PhysicalAmbientSourceCore

/-- The full truncated flow applied to the preceding signed density at one
ambient particle number. -/
def definition536Equation517PreviousSignedFullFlow
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) : Definition57Function (Definition51FullConfiguration d N) :=
  definition56TruncatedFullFlowOperator
    (family.truncated N) parameters.tau
    (definition536PreviousSignedSectorDensity data i N)
    (definition536_previousSignedSectorDensity_fullFlowFiberSummable
      data i (family.truncated N) (family.compatibility N))

/-- Concrete physical source data for equation (5.17) at one ambient
particle number `N`.

All source summands are the actual equation-(5.25) operators constructed
from certified created-molecule dynamics and the exact `AL(F)` multiplier.
The final field identifies their series with the full truncated-flow
operator only on the preceding signed density required by equation (5.36). -/
structure Definition536Equation517PhysicalAmbientSourceData
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (N : ℕ) (s_le_N : s ≤ N) where
  core : Definition536Equation517PhysicalAmbientSourceCore
    data i family N s_le_N
  sourcePointwiseSummable :
    Definition57PointwiseSummableLinearOperatorFamily core.sourceOperators
  fullFlow_eq_sourceSeries_previousSigned :
    definition536Equation517PreviousSignedFullFlow data i family N =
      definition57LinearOperatorSeries core.sourceOperators
        sourcePointwiseSummable
        (definition536PreviousSignedSectorDensity data i N)

namespace Definition536Equation517PhysicalAmbientSourceData

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {N : ℕ} {s_le_N : s ≤ N}

/-- The complete equation-(5.25) source operators on paper-facing structural
source classes. -/
def sourceOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  boundary.core.sourceOperators

/-- The reconstructed complete created-class operator family supplied by the
equation-(5.25) source data and its extensional boundary. -/
def createdOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation525PhysicalCreatedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalReconstructedFullCreatedClassOperator
    (family.truncated N) boundary.core.two_le_Lambda
      boundary.core.createdRealizations boundary.core.allowedBoundaries
      boundary.core.natural.createdNatural
      (.ofBoundary boundary.core.natural boundary.core.equation525)

/-- Pointwise summability of the reconstructed created-class family follows
from the complete equation-(5.25) source family. -/
theorem createdOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.createdOperators := by
  unfold createdOperators
  exact
    definition510Equation525PhysicalReconstructedFullCreated_pointwiseSummable
      (d := d) (N := N) (ell := i.1 + 1) (s := s)
      (epsilon := parameters.epsilon) (tau := parameters.tau)
      (parameters := parameters.definition57ParametersAt i)
      (s_le_N := s_le_N)
      (family.truncated N) boundary.core.two_le_Lambda
      boundary.core.createdRealizations boundary.core.allowedBoundaries
      boundary.core.natural boundary.core.equation525
      boundary.sourcePointwiseSummable

/-- Push the reconstructed created-class family to the broad physical pair
carrier by summing over every actual equation-(5.26) forward fiber.  This
retains all fiber multiplicities and is zero away from the realized image. -/
def physicalPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation526PhysicalForwardFiberOperator
    boundary.core.two_le_Lambda boundary.createdOperators
      boundary.createdOperators_pointwiseSummable

/-- Pointwise summability of the forward-fiber pair family is inherited from
the reconstructed created-class family. -/
theorem physicalPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalPairOperators :=
  definition510Equation526PhysicalForwardFiberOperatorsPointwiseSummable
    boundary.core.two_le_Lambda boundary.createdOperators
      boundary.createdOperators_pointwiseSummable

/-- Exact equality of the concrete source and forward-fiber pair operator
series.  Equation (5.25) reindexes to created classes; unconditional
equation-(5.26) fiber summation performs the second step. -/
theorem sourceOperatorSeries_eq_physicalPairOperatorSeries
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries boundary.physicalPairOperators
        boundary.physicalPairOperators_pointwiseSummable := by
  calc
    definition57LinearOperatorSeries boundary.sourceOperators
        boundary.sourcePointwiseSummable =
      definition57LinearOperatorSeries boundary.createdOperators
        boundary.createdOperators_pointwiseSummable :=
      by
        unfold sourceOperators
        unfold Definition536Equation517PhysicalAmbientSourceCore.sourceOperators
        unfold createdOperators
        exact
          definition510Equation525PhysicalFullExtensional_reindexedOperatorSeries
            (d := d) (N := N) (ell := i.1 + 1) (s := s)
            (epsilon := parameters.epsilon) (tau := parameters.tau)
            (parameters := parameters.definition57ParametersAt i)
            (s_le_N := s_le_N)
            (family.truncated N) boundary.core.two_le_Lambda
            boundary.core.createdRealizations boundary.core.allowedBoundaries
            boundary.core.natural boundary.core.equation525
            boundary.sourcePointwiseSummable
    _ = definition57LinearOperatorSeries boundary.physicalPairOperators
          boundary.physicalPairOperators_pointwiseSummable :=
      definition510Equation526PhysicalForwardFiberOperatorSeries_eq
        boundary.core.two_le_Lambda boundary.createdOperators
          boundary.createdOperators_pointwiseSummable

/-! ## Strict physical regular and error branches -/

/-- The forward-fiber operator family restricted to strict physical regular
pair classes. -/
def physicalRegularPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalRegularPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalPairOperators pairClass.1

/-- The forward-fiber operator family restricted to strict physical exact-
error pair classes. -/
def physicalErrorPairOperators
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation526PhysicalErrorPairClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  fun pairClass ↦ boundary.physicalPairOperators pairClass.1

/-- The regular physical pair branch is pointwise summable. -/
theorem physicalRegularPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalRegularPairOperators :=
  definition510Equation517Physical_regularPointwiseSummable
    boundary.physicalPairOperators
    boundary.physicalPairOperators_pointwiseSummable

/-- The exact-error physical pair branch is pointwise summable. -/
theorem physicalErrorPairOperators_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalErrorPairOperators :=
  definition510Equation517Physical_errorPointwiseSummable
    boundary.physicalPairOperators
    boundary.physicalPairOperators_pointwiseSummable

/-- The actual retained error operator obtained by summing the genuine
strict physical discarded-complement fiber. -/
def physicalRetainedActualErrorOperator
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition510Equation517PhysicalErrorRetainedClass
        N (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation517PhysicalRetainedActualErrorOperator
    boundary.physicalErrorPairOperators
    boundary.physicalErrorPairOperators_pointwiseSummable

/-- The retained actual-error family is pointwise summable, with no new
analytic boundary. -/
theorem physicalRetainedActualErrorOperator_pointwiseSummable
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.physicalRetainedActualErrorOperator :=
  definition510Equation517Physical_retainedActualErrorPointwiseSummable
    boundary.physicalErrorPairOperators
    boundary.physicalErrorPairOperators_pointwiseSummable

/-! ## The source-facing fixed-`N` equation-(5.17) specialization -/

/-- On the previous signed density, the full truncated-flow output is the
strict physical pair-operator series. -/
theorem fullFlow_eq_physicalPairOperatorSeries_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      definition57LinearOperatorSeries boundary.physicalPairOperators
        boundary.physicalPairOperators_pointwiseSummable
        (definition536PreviousSignedSectorDensity data i N) := by
  change definition536Equation517PreviousSignedFullFlow data i family N = _
  rw [boundary.fullFlow_eq_sourceSeries_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      operator (definition536PreviousSignedSectorDensity data i N))
    boundary.sourceOperatorSeries_eq_physicalPairOperatorSeries

/-- The fixed-`N` physical equation-(5.17) split on the preceding signed
density, before collapsing the exact-error complement fiber. -/
theorem fullFlow_eq_regularPair_add_errorPair_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.physicalErrorPairOperators
          boundary.physicalErrorPairOperators_pointwiseSummable)
        (definition536PreviousSignedSectorDensity data i N) := by
  rw [boundary.fullFlow_eq_physicalPairOperatorSeries_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      operator (definition536PreviousSignedSectorDensity data i N))
    (definition510Equation517Physical_pairOperatorSeries_eq_regular_add_error
      boundary.physicalPairOperators
      boundary.physicalPairOperators_pointwiseSummable)

/-- The fixed-`N` physical equation-(5.17) split with the actual error branch
indexed only by strict physical retained error classes.  The inner
discarded-complement sum and every quotient multiplicity are preserved by
the proved strict fiber collapse. -/
theorem fullFlow_eq_regularPair_add_retainedActualError_previousSigned
    (boundary : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) :
    definition56TruncatedFullFlowOperator
        (family.truncated N) parameters.tau
        (definition536PreviousSignedSectorDensity data i N)
        (definition536_previousSignedSectorDensity_fullFlowFiberSummable
          data i (family.truncated N) (family.compatibility N)) =
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable +
        definition57LinearOperatorSeries
          boundary.physicalRetainedActualErrorOperator
          boundary.physicalRetainedActualErrorOperator_pointwiseSummable)
        (definition536PreviousSignedSectorDensity data i N) := by
  rw [boundary.fullFlow_eq_regularPair_add_errorPair_previousSigned]
  exact congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d N) ↦
      (definition57LinearOperatorSeries
          boundary.physicalRegularPairOperators
          boundary.physicalRegularPairOperators_pointwiseSummable + operator)
        (definition536PreviousSignedSectorDensity data i N))
    (definition510Equation517Physical_errorPairOperatorSeries_eq_retainedActualError
      boundary.physicalErrorPairOperators
      boundary.physicalErrorPairOperators_pointwiseSummable)

end Definition536Equation517PhysicalAmbientSourceData

end

end Boltzmann.HardSphere
