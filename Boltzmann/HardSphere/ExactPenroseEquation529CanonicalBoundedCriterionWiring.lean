module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalBoundedOrientedDocking
public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedFactorizedWiring

/-!
# Canonical bounded criterion wiring for equations (5.29) and (5.15)

The all-O deletion normal-form criterion selects the endpoint-local witnesses
needed by canonical bounded oriented docking.  This module feeds the resulting
bounded permuted ambient coherence into the factorized equation-(5.29) wiring
and concludes fixed-`N` carrier-exact equation (5.15).

The deletion family, normal-form criterion, dynamics covariance, local
governing-value boundary, associated transports, flow covariance, and
`AL'(F)` factor naturality all remain explicit.  No global rule equivariance,
cross-`N` stability, docking inhabitant, or equation-(5.15) premise is added.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The global all-O normal-form criterion supplies the endpoint witness
family and hence bounded canonical permuted ambient coherence. -/
theorem
    definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_ofAllODeletionIsoNormalFormCriterion
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    (criterion : AllODeletionIsoNormalFormCriterion)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant) :
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        globalDeletion) :=
  definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary
    globalDeletion hcovariant localGoverning
    (definition57ExactCanonicalBoundedDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      criterion globalDeletion)

set_option maxHeartbeats 1000000 in
/-- Canonical bounded equation (5.15) for the artificial Penrose operator in
the factorized equation-(5.29) presentation, conditional on the explicit
normal-form, local-governing, flow, and `AL'(F)` naturality premises. -/
theorem
    definition510Equation529CanonicalBounded_equation515_ofAllODeletionIsoNormalFormCriterion
    {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilonT}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau}
    {allowedPrime :
      Definition510Equation529BoundedCarrierExactFactorFamily d N ell}
    (criterion : AllODeletionIsoNormalFormCriterion)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (flowMap_covariant : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529BoundedCarrierExactFactorNaturality
        allowedPrime) :
    Definition57BoundedEquation515CarrierExact d N ell
      (definition510Equation529BoundedFactorizedPresentation_ofUniform
        truncated
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          globalDeletion)
        associated allowedPrime).artificialPenroseOperator :=
  definition510Equation529Bounded_equation515_ofPermutedAmbientCoherence
    (definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_ofAllODeletionIsoNormalFormCriterion
      globalDeletion criterion hcovariant localGoverning)
    flowMap_covariant allowedPrime_natural

end

end Boltzmann.HardSphere
