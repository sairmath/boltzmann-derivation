module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalOrientedPairDocking
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalWiring

/-!
# Equation (5.15) from canonical oriented docking

The canonical oriented joined-pair docking family, together with canonical
cluster docking, supplies the complete permuted ambient coherence boundary.
This module inserts that boundary into the canonical equation-(5.29) wiring
and states equation (5.15) without an additional joined-pair docking premise.

The selected all-O deletions and their normal-form witnesses, the ambient
label hypotheses, relabel covariance, rule equivariance, flow-map conjugacy,
and `AL'(F)` naturality all remain visible inputs.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Equation (5.15) after canonical oriented docking discharges both
presentation branches.  Flow-map conjugacy and `AL'(F)` naturality remain
explicit paper-facing premises. -/
theorem definition510Equation529Canonical_equation515_ofCanonicalOrientedDocking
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
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (canonicalWitness : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling)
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
  definition510Equation529Canonical_equation515_ofPermuted
    (definition57ExactCanonicalPermutedAmbientCoherenceBoundary
      globalDeletion labelBounds labelInjective hcovariant hequivariant
      canonicalWitness)
    flowMap_covariant allowedPrime_natural

set_option maxHeartbeats 1000000 in
/-- Unit-allowed-prime specialization of the canonical oriented
equation-(5.15) endpoint. -/
theorem definition510Equation529Canonical_equation515_ofCanonicalOrientedDocking_unit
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
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (canonicalWitness : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling)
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
  definition510Equation529Canonical_equation515_ofCanonicalOrientedDocking
    globalDeletion labelBounds labelInjective hcovariant hequivariant
    canonicalWitness flowMap_covariant
    (definition510Equation529UnitFactorFamily_natural d ell)

end

end Boltzmann.HardSphere
