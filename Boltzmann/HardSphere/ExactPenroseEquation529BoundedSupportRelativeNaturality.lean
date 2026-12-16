module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedRetainedCommonDynamics
public import Boltzmann.HardSphere.ExactPenroseEquation529PhysicalSplitRetainedPresentation

/-!
# Support-relative bounded naturality of equation (5.29)

Equation (5.15) compares two molecule carriers.  A pointwise retained
equation-(5.29) datum at one physical split output is therefore insufficient.
This file records the exact pairwise boundary: both endpoints carry
pointwise presentations, and the transport and two complete multipliers are
covariant along one bounded order-preserving non-root relabeling.

For retained data, transport covariance is derived from covariance of the
actual associated flow maps.  It is not assumed at the operator level, and
covariance of the assembled artificial Penrose operator is the conclusion.
The two multiplier covariance clauses remain explicit because common rule
or truncated-dynamics data do not identify independently chosen full
equation-(5.10) carrier boundaries or `AL'(F)` interaction contexts.

This support-relative result requires retained data at both endpoints.  It
does not prove that the physical split image is stable under every bounded
relabeling, does not totalize outside that image, and makes no static
exact-`F` coverage claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Generic pairwise component naturality -/

/-- Componentwise covariance of two pointwise bounded equation-(5.29)
presentations along one relabeling.  No assembled-operator covariance is a
field. -/
structure Definition510Equation529BoundedCarrierExactPairNaturality
    {d N ell : ℕ}
    {source target : Definition57BoundedOneLayerMolecule N ell}
    (sourcePresentation :
      Definition510Equation529BoundedCarrierExactPresentationAt
        d N ell source)
    (targetPresentation :
      Definition510Equation529BoundedCarrierExactPresentationAt
        d N ell target)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) : Prop where
  transport_covariant :
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        targetPresentation.transport =
      sourcePresentation.transport
  truncatedIndicator_covariant : ∀ targetZ,
    targetPresentation.truncatedIndicator targetZ =
      sourcePresentation.truncatedIndicator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀ targetZ,
    targetPresentation.allowedPrimeNoninteractionMultiplier targetZ =
      sourcePresentation.allowedPrimeNoninteractionMultiplier
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529BoundedCarrierExactPairNaturality

/-- Pairwise component covariance implies equation-(5.15) covariance for the
two supported equation-(5.29) operators.  O-atom sign covariance is derived
from the underlying molecule-data isomorphism. -/
theorem artificialPenroseOperator_covariant
    {d N ell : ℕ}
    {source target : Definition57BoundedOneLayerMolecule N ell}
    {sourcePresentation :
      Definition510Equation529BoundedCarrierExactPresentationAt
        d N ell source}
    {targetPresentation :
      Definition510Equation529BoundedCarrierExactPresentationAt
        d N ell target}
    {relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target}
    (natural : Definition510Equation529BoundedCarrierExactPairNaturality
      sourcePresentation targetPresentation relabeling) :
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        targetPresentation.artificialPenroseOperator =
      sourcePresentation.artificialPenroseOperator := by
  let coordinate := definition57MoleculeDataIsoConfigurationEquiv (d := d)
    relabeling.dataIso
  change definition57ConjugateLinearOperator coordinate
      (overlapAtomSign target.1.molecule.data •
        targetPresentation.transport.comp
          ((definition57MultiplicationOperator
              targetPresentation.truncatedIndicator).comp
            (definition57MultiplicationOperator
              targetPresentation.allowedPrimeNoninteractionMultiplier))) =
    overlapAtomSign source.1.molecule.data •
      sourcePresentation.transport.comp
        ((definition57MultiplicationOperator
            sourcePresentation.truncatedIndicator).comp
          (definition57MultiplicationOperator
            sourcePresentation.allowedPrimeNoninteractionMultiplier))
  rw [definition57ConjugateLinearOperator_smul,
    definition57ConjugateLinearOperator_comp,
    definition57ConjugateLinearOperator_comp,
    overlapAtomSign_eq_of_boundedRelabeling source target relabeling,
    natural.transport_covariant]
  have truncated_covariant :=
    definition57ConjugateLinearOperator_multiplicationOperator
      coordinate sourcePresentation.truncatedIndicator
      targetPresentation.truncatedIndicator
      natural.truncatedIndicator_covariant
  have allowed_covariant :=
    definition57ConjugateLinearOperator_multiplicationOperator
      coordinate sourcePresentation.allowedPrimeNoninteractionMultiplier
      targetPresentation.allowedPrimeNoninteractionMultiplier
      natural.allowedPrimeNoninteractionMultiplier_covariant
  rw [truncated_covariant, allowed_covariant]

end Definition510Equation529BoundedCarrierExactPairNaturality

/-! ## Retained-datum flow-level criterion -/

/-- Non-circular pairwise naturality data for two bounded retained
equation-(5.29) data.  Transport covariance is stated for the prescribed flow
maps; the two complete normalized multipliers remain separate. -/
structure Definition510Equation529BoundedRetainedDatumPairNaturality
    {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {source target : Definition57BoundedOneLayerMolecule N ell}
    (sourceDatum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau source)
    (targetDatum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau target)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) : Prop where
  flowMap_covariant : ∀ targetZ,
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso
        (targetDatum.associatedAtBoundedMolecule.flow.flowMap tau.1 targetZ) =
      sourceDatum.associatedAtBoundedMolecule.flow.flowMap tau.1
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  truncatedIndicator_covariant : ∀ targetZ,
    targetDatum.toCarrierExactPresentationAt.truncatedIndicator targetZ =
      sourceDatum.toCarrierExactPresentationAt.truncatedIndicator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrimeNoninteractionMultiplier_covariant : ∀ targetZ,
    targetDatum.toCarrierExactPresentationAt.allowedPrimeNoninteractionMultiplier
        targetZ =
      sourceDatum.toCarrierExactPresentationAt.allowedPrimeNoninteractionMultiplier
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529BoundedRetainedDatumPairNaturality

/-- Flow-map covariance and covariance of the two complete retained
multipliers imply support-relative bounded equation (5.15). -/
theorem artificialPenroseOperator_covariant
    {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {source target : Definition57BoundedOneLayerMolecule N ell}
    {sourceDatum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau source}
    {targetDatum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau target}
    {relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target}
    (natural : Definition510Equation529BoundedRetainedDatumPairNaturality
      sourceDatum targetDatum relabeling) :
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso)
        targetDatum.toCarrierExactPresentationAt.artificialPenroseOperator =
      sourceDatum.toCarrierExactPresentationAt.artificialPenroseOperator := by
  apply Definition510Equation529BoundedCarrierExactPairNaturality.artificialPenroseOperator_covariant
      (sourcePresentation := sourceDatum.toCarrierExactPresentationAt)
      (targetPresentation := targetDatum.toCarrierExactPresentationAt)
      (relabeling := relabeling)
  refine
    { transport_covariant := ?_
      truncatedIndicator_covariant := natural.truncatedIndicator_covariant
      allowedPrimeNoninteractionMultiplier_covariant :=
        natural.allowedPrimeNoninteractionMultiplier_covariant }
  exact definition57AssociatedTransportOperator_covariant_of_flowMap
    source.1 target.1 sourceDatum.associatedAtBoundedMolecule
      targetDatum.associatedAtBoundedMolecule
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso)
      natural.flowMap_covariant

end Definition510Equation529BoundedRetainedDatumPairNaturality

end

end Boltzmann.HardSphere
