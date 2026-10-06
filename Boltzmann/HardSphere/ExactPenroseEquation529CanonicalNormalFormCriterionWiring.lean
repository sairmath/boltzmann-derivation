module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalNormalFormCriterion
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalOrientedWiring

/-!
# Equation (5.15) from the all-O normal-form criterion

This module replaces the explicit canonical docking-witness family in the
canonical equation-(5.29) wiring by the global all-O-deletion normal-form
criterion.  It gives the general equation-(5.15) endpoint and its unit-factor
specialization.

The selected deletions, label hypotheses, relabel covariance, rule
equivariance, flow-map conjugacy, and `AL'(F)` naturality remain visible.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Canonical equation (5.15) with the explicit docking-witness family replaced
by the single all-O-deletion normal-form criterion. -/
theorem
    definition510Equation529Canonical_equation515_ofAllODeletionIsoNormalFormCriterion
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (criterion : AllODeletionIsoNormalFormCriterion)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529CarrierExactFactorNaturality allowedPrime) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated allowedPrime).toPresentation.artificialPenroseOperator :=
  definition510Equation529Canonical_equation515_ofCanonicalOrientedDocking
    globalDeletion labelBounds labelInjective hcovariant hequivariant
    (definition57ExactCanonicalDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      criterion globalDeletion)
    flowMap_covariant allowedPrime_natural

set_option maxHeartbeats 1000000 in
/-- Unit-factor specialization of the criterion-based canonical
equation-(5.15) endpoint. -/
theorem
    definition510Equation529Canonical_equation515_ofAllODeletionIsoNormalFormCriterion_unit
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    (criterion : AllODeletionIsoNormalFormCriterion)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated
        (definition510Equation529UnitFactorFamily d
          ell)).toPresentation.artificialPenroseOperator :=
  definition510Equation529Canonical_equation515_ofCanonicalOrientedDocking_unit
    globalDeletion labelBounds labelInjective hcovariant hequivariant
    (definition57ExactCanonicalDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      criterion globalDeletion)
    flowMap_covariant

end

end Boltzmann.HardSphere
