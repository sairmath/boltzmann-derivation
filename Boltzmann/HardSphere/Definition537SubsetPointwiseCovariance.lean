module

public import Boltzmann.HardSphere.Definition537NormalizedRetainedFiberProjection
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorClassFirst

/-!
# Subset normalization from pointwise covariance

The paper-root actual-error class-first boundary carries the equation-(5.37)
subset covariance as an equality of complete integrated aggregates: the value
attached to an arbitrary admissible tail subset equals the value attached to
the normalized one.  That is a statement about a series of integrals over a
placement fiber.

The previous modules built the placement-fiber correspondence between any two
admissible tail subsets.  With it the aggregate equality follows from a single
pointwise identity: at each placement and each tail configuration, the source
tail term at the given subset equals the source tail term at the moved
placement over the other subset.

This module records that pointwise identity as a named interface and performs
the reduction.

The pointwise identity is the genuine Definition-5.7(2c) content read at one
placement: it says the retained actual-error source operator takes the same
value at a retained class and at its image under the equation-(5.37)
normalization.  That normalization is the relabeling for which
`Definition537SubsetRetainedMolecule.orderPreservingRelabeling` supplies a
Definition-5.7(2c) certificate, but this module does not formalize the link
between the placement-fiber correspondence used here and that certificate, and
it does not prove the identity.  The identity is carried as a visible
hypothesis throughout.

This is a change of shape, not a removal of a hypothesis.  The aggregate
covariance is replaced by a pointwise covariance family of the same logical
status; what is gained is that the residual assumption no longer mentions a
series or an integral, so it can be attacked by the Definition-5.7(2c)
machinery directly.

No measure-preserving coordinate change appears anywhere in the reduction.
The source tail term depends on the tail configuration only through the
appended ambient output, which both subsets share; the subsets differ only in
which retained class indexes the operator.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## The pointwise covariance interface -/

/-- Pointwise Definition-5.7(2c) covariance of the actual-error source tail
term between two admissible tail subsets of one Definition-5.11 error class.

The two sides use the same tail configuration; only the retained class
indexing the source operator moves, along the equation-(5.37) placement-fiber
correspondence. -/
def Definition537PhysicalActualErrorSubsetPointwiseCovariance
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
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class) :
    Prop :=
  ∀ (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (tail : Boltzmann.Configuration d n),
    definition537PhysicalActualErrorEquation517SourceTailTerm data i family
        sources z n ⟨definition511Class, subset, placement⟩ tail =
      definition537PhysicalActualErrorEquation517SourceTailTerm data i family
        sources z n
        ⟨definition511Class, target,
          definition537PhysicalErrorTailPlacementFiberNormalize subset target
            placement⟩
        tail

/-! ## The aggregate equality from the pointwise family -/

/-- Pointwise covariance transports the complete integrated subset aggregate.

The placement index is changed by the equation-(5.37) placement-fiber
equivalence, and the integrands are then equal by hypothesis. -/
theorem definition537PhysicalActualErrorIntegratedSubsetSourceTerm_eq_of_pointwiseCovariance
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
    (covariance : Definition537PhysicalActualErrorSubsetPointwiseCovariance
      data i family sources z n definition511Class subset target) :
    definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i family
        sources z n definition511Class subset =
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i family
        sources z n definition511Class target := by
  classical
  have reindexed :=
    (definition537PhysicalErrorTailPlacementFiberNormalizeEquiv subset
      target).tsum_eq
      (fun placement : Definition537PhysicalErrorTailPlacementFiber target ↦
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm data i
            family sources z n
              ⟨definition511Class, target, placement⟩ tail ∂volume)
  refine Eq.trans ?_ reindexed
  refine tsum_congr fun placement ↦ ?_
  exact congrArg
    (fun integrand : Boltzmann.Configuration d n → ℝ ↦
      ∫ tail, integrand tail ∂volume)
    (funext fun tail ↦ covariance placement tail)

/-! ## The support-conditional boundary from pointwise covariance -/

/-- Construct the paper-root support-conditional subset covariance boundary
from the pointwise covariance family.

Only the shape of the assumption changes.  The aggregate equality is replaced
by a pointwise family of the same logical status, still a visible hypothesis;
nothing is proved unconditionally here. -/
theorem Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary.of_pointwiseCovariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    (covariance : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (_support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (nonroot_le :
        definition537Definition511FErrorParticleCount definition511Class - s ≤
          n)
      (subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class),
      Definition537PhysicalActualErrorSubsetPointwiseCovariance data i family
        sources z n definition511Class subset
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n
          definition511Class nonroot_le)) :
    Definition537PhysicalPaperRootActualErrorSupportConditionalSubsetCovarianceBoundary
      data i family sources z n where
  subset_eq_normalized definition511Class support nonroot_le subset :=
    definition537PhysicalActualErrorIntegratedSubsetSourceTerm_eq_of_pointwiseCovariance
      data i family sources z n definition511Class subset _
      (covariance definition511Class support nonroot_le subset)

end

end Boltzmann.HardSphere
