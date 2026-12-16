module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalClusterDocking
public import Boltzmann.HardSphere.ExactPenroseEquation529FullDockingWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529CanonicalWiring

/-!
# Equation (5.15) from canonical cluster docking

The canonical cluster-docking family is inserted into the full-docking
assembly of equation (5.15).  Thus the cluster side of Footnote 8 is
discharged by a canonical docking witness for every order-preserving
non-root relabeling, while the joined-pair docking family remains an
explicit premise.

The other visible inputs are precisely relabel covariance of the partial
dynamics, equivariance of the evolution rule, the selected all-O deletions
and their label conditions, flow-map conjugacy, and naturality of the
`AL'(F)` factor family.  No canonical joined-pair docking datum is asserted
in this module.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- Equation (5.15) at the canonical carrier family after constructing
the complete cluster-docking family from per-relabeling canonical docking
witnesses.  Joined-pair docking remains an explicit paper-facing input. -/
theorem definition510Equation529Canonical_equation515_ofCanonicalClusterDocking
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
    (pairDocking : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source),
      Definition57ExactEquation510JoinedPairDocking
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
        relabeling pair)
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
        associated allowedPrime).toPresentation.artificialPenroseOperator := by
  simpa only [definition510Equation529CanonicalFactorizedRealization] using
    (definition510Equation529_equation515_ofFullDocking
      (truncated := truncated)
      (family :=
        definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
      (epsilon := epsilon) (tau := tau) (associated := associated)
      (allowedPrime := allowedPrime)
      hcovariant hequivariant
      (definition57ExactCanonicalClusterMoleculeDockingFamily
        globalDeletion labelBounds labelInjective canonicalWitness)
      pairDocking flowMap_covariant allowedPrime_natural)

/-- The canonical-cluster equation-(5.15) endpoint for the unit
allowed-prime family, corresponding to a selection with no residual
allowed pairs.  The canonical witness and joined-pair docking inputs remain
unchanged. -/
theorem definition510Equation529Canonical_equation515_ofCanonicalClusterDocking_unit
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
    (pairDocking : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source),
      Definition57ExactEquation510JoinedPairDocking
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
        relabeling pair)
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
  definition510Equation529Canonical_equation515_ofCanonicalClusterDocking
    globalDeletion labelBounds labelInjective hcovariant hequivariant
    canonicalWitness pairDocking flowMap_covariant
    (definition510Equation529UnitFactorFamily_natural d ell)

end

end Boltzmann.HardSphere
