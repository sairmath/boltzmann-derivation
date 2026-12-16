module

public import Boltzmann.HardSphere.Definition537NormalizationIsOrderPreserving
public import Boltzmann.HardSphere.Definition537SubsetPointwiseCovariance

/-!
# The equation-(5.37) covariance as a Definition-5.7(2c) source invariance

The reduction of the equation-(5.37) subset covariance left one residual: a
pointwise identity indexed by an admissible tail subset, a placement in its
fiber, and a tail configuration.  The previous module identified the map that
identity compares along as a Definition-5.7(2c) order-preserving non-root
relabeling.  This module uses that to restate the residual as a single
property of the source data.

The property is that the retained actual-error source operator depends on its
retained class only up to Definition-5.7(2c) relabeling of representatives.
That is the paper's invariance, stated once, with no reference to tail
subsets, placements, tail configurations, series, or integrals.

The restatement is a change of shape, not a removal of a hypothesis.  The
invariance is a visible named assumption; nothing becomes unconditional.  It
is also, deliberately, a logically stronger input than the pointwise family it
discharges: it quantifies over all related pairs of retained classes, not only
over those arising from an equation-(5.37) normalization.  It is stated that
way because that is the form the paper asserts and the form in which it could
be established once for the source data.  The survey
recorded with the previous commit stands: the source data carries no
invariance field, and the equation-(5.26) pair classes are quotients by
label-preserving physical isomorphism, so this cannot be derived.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Retained classes related by an order-preserving relabeling -/

/-- Two strict retained classes are related when some representatives of them
are related by a Definition-5.7(2c) order-preserving non-root relabeling. -/
def Definition57OrderPreservingRelatedRetainedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (first second : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Prop :=
  ∃ (firstRepresentative secondRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        N ell s parameters),
    definition510Equation517PhysicalRetainedClass firstRepresentative =
        first ∧
      definition510Equation517PhysicalRetainedClass secondRepresentative =
          second ∧
        Nonempty (Definition57OrderPreservingNonrootRelabeling
          firstRepresentative.1 secondRepresentative.1)

/-- A retained class carrying the first admissible tail subset is related to
its equation-(5.37) normalization. -/
theorem definition537OrderPreservingRelated_normalize
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (first second : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset retained = first.1) :
    Definition57OrderPreservingRelatedRetainedClass retained
      (Definition510Equation517PhysicalRetainedClass.normalize retained
        (definition537TailSubsetNormalizationNatPermutation s first second)
        (definition537TailSubsetNormalizationNatPermutation_admissible s first
          second)) := by
  revert carries
  refine Quotient.inductionOn retained ?_
  intro representative carries
  exact ⟨representative,
    Definition510Equation517PhysicalRetainedRepresentative.normalize
      representative
      (definition537TailSubsetNormalizationNatPermutation s first second)
      (definition537TailSubsetNormalizationNatPermutation_admissible s first
        second),
    rfl, rfl,
    ⟨definition537NormalizeRepresentative_orderPreservingRelabeling
      representative first second carries⟩⟩

/-! ## The source-level invariance -/

/-- The retained actual-error source operator depends on its retained class
only up to Definition-5.7(2c) order-preserving non-root relabeling.

This is the paper's equation-(5.37) covariance input, stated once on the
source data. -/
def Definition536Equation517PhysicalRetainedActualErrorOrderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {N : ℕ} {s_le_N : s ≤ N}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N) : Prop :=
  ∀ first second : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i),
    Definition57OrderPreservingRelatedRetainedClass first.1 second.1 →
      source.physicalRetainedActualErrorOperator first =
        source.physicalRetainedActualErrorOperator second

/-! ## The pointwise covariance from the invariance -/

/-- The source-level invariance yields the pointwise covariance of the
equation-(5.37) reduction at every pair of admissible tail subsets. -/
theorem definition537PhysicalActualErrorSubsetPointwiseCovariance_of_orderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset target :
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class)
    (invariance :
      Definition536Equation517PhysicalRetainedActualErrorOrderPreservingInvariance
        (sources (s + n) (by omega))) :
    Definition537PhysicalActualErrorSubsetPointwiseCovariance data i family
      sources z n definition511Class subset target := by
  intro placement tail
  have related :=
    definition537OrderPreservingRelated_normalize placement.1.1.1 subset target
      (congrArg Subtype.val placement.2)
  have operator_eq :=
    invariance placement.1.1
      (definition537PhysicalErrorTailPlacementFiberNormalize subset target
        placement).1.1
      related
  exact congrArg
    (fun operator :
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)) ↦
      operator (definition536PreviousSignedSectorDensity data i (s + n))
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail)))
    operator_eq

/-! ## The boundary from the invariance -/

/-- Construct the paper-root support-conditional subset covariance boundary
from the source-level Definition-5.7(2c) invariance.

Only the shape of the assumption changes.  The subset-, placement- and
tail-indexed pointwise family is replaced by one invariance property of the
source data, still a visible hypothesis of the same standing. -/
theorem Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary.of_orderPreservingInvariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (invariance :
      Definition536Equation517PhysicalRetainedActualErrorOrderPreservingInvariance
        (sources (s + n) (by omega))) :
    Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n :=
  Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary.of_pointwiseCovariance
    (fun definition511Class _support _nonroot_le subset ↦
      definition537PhysicalActualErrorSubsetPointwiseCovariance_of_orderPreservingInvariance
        data i family sources z n definition511Class subset _ invariance)

end

end Boltzmann.HardSphere
