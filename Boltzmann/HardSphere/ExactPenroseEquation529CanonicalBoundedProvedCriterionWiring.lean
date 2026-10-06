module

public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalBoundedCriterionWiring

/-!
# Canonical bounded wiring from proved O-deletion confluence

Global confluence of complete O-deletion chains supplies the normal-form
criterion used by canonical bounded docking.  Consequently the selected
bounded deletion family yields permuted ambient coherence without a separate
normal-form or fullness premise.  Feeding that coherence into the factorized
equation-(5.29) presentation gives bounded carrier-exact equation (5.15).

The deletion family remains explicit because global confluence compares
complete chains that have already been selected; it does not construct a
complete chain for every molecule.  The dynamical, flow, and candidate
`AL'(F)` naturality boundaries also remain explicit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Proved global O-deletion confluence supplies bounded canonical permuted
ambient coherence for every explicitly selected bounded deletion family. -/
theorem
    definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_ofProvedAllODeletionIsoNormalFormCriterion
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant) :
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        globalDeletion) :=
  definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary_ofAllODeletionIsoNormalFormCriterion
    globalDeletion allODeletionIsoNormalFormCriterion_proved hcovariant
    localGoverning

set_option maxHeartbeats 1000000 in
/-- Proved global O-deletion confluence removes the normal-form premise from
the canonical bounded equation-(5.15) endpoint. -/
theorem
    definition510Equation529CanonicalBounded_equation515_ofProvedAllODeletionIsoNormalFormCriterion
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
  definition510Equation529CanonicalBounded_equation515_ofAllODeletionIsoNormalFormCriterion
    globalDeletion allODeletionIsoNormalFormCriterion_proved hcovariant
    localGoverning flowMap_covariant allowedPrime_natural

end

end Boltzmann.HardSphere
