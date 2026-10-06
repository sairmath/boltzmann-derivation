module

public import Boltzmann.HardSphere.ExactPenroseEquation510PairDocking
public import Boltzmann.HardSphere.ExactPenroseEquation529PermutedWiring

/-!
# Equation (5.15) from the four-input permuted boundary

The permuted ambient coherence boundary assembles from relabel
covariance, rule equivariance, and the cluster and joined-pair docking
families.  Composing that assembly with the permuted wiring of the
factorized realization states equation (5.15) for the assembled
artificial Penrose operator directly from those four inputs together
with the flow-map conjugacy and the `AL'(F)` naturality.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- Equation (5.15) for the assembled artificial Penrose operator, from
relabel covariance, rule equivariance, the two docking families, the
flow-map conjugacy, and `AL'(F)` naturality. -/
theorem definition510Equation529_equation515_ofFullDocking
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (clusterDocking : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (cluster : Definition57ExactCluster source.molecule),
      Definition57ExactEquation510ClusterMoleculeDocking family
        relabeling cluster)
    (pairDocking : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source),
      Definition57ExactEquation510JoinedPairDocking family relabeling
        pair)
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
      (definition510Equation529FactorizedRealization_ofUniform
        truncated family epsilon tau associated
        allowedPrime).toPresentation.artificialPenroseOperator :=
  definition510Equation529_equation515_ofPermutedAmbientCoherence
    (Definition57ExactEquation510PermutedAmbientCoherenceBoundary.of_fullDocking
      hcovariant hequivariant clusterDocking pairDocking)
    flowMap_covariant allowedPrime_natural

end

end Boltzmann.HardSphere
