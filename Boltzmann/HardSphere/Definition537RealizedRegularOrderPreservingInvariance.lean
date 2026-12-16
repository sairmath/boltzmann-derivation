module

public import Boltzmann.HardSphere.Definition537RealizedRegularSubsetPointwiseCovariance
public import Boltzmann.HardSphere.Definition537OrderPreservingSourceInvariance

/-!
# The realized regular covariance as a Definition-5.7(2c) invariance

The regular subset covariance was reduced to a pointwise identity indexed by an
admissible tail subset, a realized placement in its fiber, and a tail
configuration.  This module restates that residual as one invariance property,
mirroring what was done on the error branch.

The property is that the supported factorized operator of the factorization
boundary depends on its realized retained class only up to Definition-5.7(2c)
relabeling.  The relation it quantifies over is the same common-layer relation
the error branch uses, so nothing about it is new.

Two things must be said plainly about how this differs from the error branch.

First, the error invariance is a property of a field of the source data, namely
the retained actual-error operator.  This one is a property of an operator the
*boundary* supplies: the supported factorized operator is the Penrose block at
the retained class composed with the supported discarded-block operator, and
the factorization boundaries at two different retained classes are
independently chosen structures, with their own enumerations of their own
complement fibers and their own discarded blocks.  So this invariance asserts
strictly more than invariance of the Penrose block: it also asserts that two
independently chosen discarded-block sums agree.  Nothing in the factorization
family forces that, and it is not proved here.

Second, the support-transport hypothesis introduced with the pointwise
reduction is still carried.  Discharging it remains a separate body of work.

This is a change of shape, not a removal of a hypothesis.  Nothing becomes
unconditional.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-! ## The factorized source invariance -/

/-- The supported factorized operator depends on its realized retained class
only up to Definition-5.7(2c) order-preserving relabeling.

Unlike the error-branch invariance, which constrains a field of the source
data, this constrains an operator supplied by the factorization boundary.
Because the boundaries at two retained classes are independently chosen, the
statement asserts both invariance of the Penrose block and agreement of two
independently chosen discarded-block sums. -/
def Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {n : ℕ}
    {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n))}
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock) : Prop :=
  ∀ first second :
      Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
        (by omega) (sources (s + n) (by omega)).core.two_le_Lambda,
    Definition57OrderPreservingRelatedRetainedClass first.1.1 second.1.1 →
      (factorization.atRetained first).supportedFactorizedOperator =
        (factorization.atRetained second).supportedFactorizedOperator

/-! ## The pointwise covariance from the invariance -/

/-- The factorized invariance yields the realized regular pointwise covariance
at every pair of admissible tail subsets. -/
theorem definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance_of_orderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset target : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (invariance :
      Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
        factorization) :
    Definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance
      data i family sources z n penroseBlock factorization support subset
      target := by
  intro placement tail
  have related :=
    definition537OrderPreservingRelated_normalize placement.1.1.1.1 subset
      target (congrArg Subtype.val placement.1.2)
  have operator_eq :=
    invariance
      (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        placement)
      (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
        (definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalize
          support subset target placement))
      related
  exact congrArg
    (fun operator :
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)) ↦
      operator (definition536PreviousSignedSectorDensity data i (s + n))
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail)))
    operator_eq

/-! ## The boundary from the invariance -/

/-- Construct the realized regular subset aggregate covariance boundary from
the factorized Definition-5.7(2c) invariance.

Only the shape of the assumptions changes.  The subset-, placement- and
tail-indexed pointwise family is replaced by one invariance property, and the
support-transport hypothesis is carried unchanged.  Nothing is proved
unconditionally. -/
theorem Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary.of_orderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n))}
    {factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock}
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (representativeSubset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (invariance :
      Definition537PhysicalPaperRootRealizedRegularFactorizedOrderPreservingInvariance
        factorization) :
    Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
      (sources (s + n) (by omega)) definition511Class representativeSubset
      (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources z n penroseBlock factorization) :=
  Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary.of_pointwiseCovariance
    support representativeSubset
    (fun subset ↦
      definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance_of_orderPreservingInvariance
        data i family sources z n penroseBlock factorization support subset
        representativeSubset invariance)

end

end Boltzmann.HardSphere
