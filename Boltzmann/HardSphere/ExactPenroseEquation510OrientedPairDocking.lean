module

public import Boltzmann.HardSphere.ExactPenroseEquation510PairSwapDocking

/-!
# Oriented joined-pair docking for equation (5.10)

Each carrier boundary presents an intrinsically unordered joined cluster-edge
pair in an ordered first/second form.  Transport of the unordered pair gives
exactly two presentation branches: aligned or swapped.  This module packages
those alternatives and derives the joined-pair clause of the permuted ambient
coherence boundary uniformly across both branches.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The two exhaustive presentation orientations for docking one transported
unordered joined cluster-edge pair. -/
inductive Definition57ExactEquation510OrientedJoinedPairDocking
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  | aligned : Definition57ExactEquation510JoinedPairDocking family
      relabeling pair →
      Definition57ExactEquation510OrientedJoinedPairDocking
        family relabeling pair
  | swapped : Definition57ExactEquation510SwappedJoinedPairDocking family
      relabeling pair →
      Definition57ExactEquation510OrientedJoinedPairDocking
        family relabeling pair

set_option maxHeartbeats 1000000 in
/-- Either presentation orientation gives the target-event/pulled-source-event
equivalence required by permuted ambient coherence. -/
theorem definition57ExactJoinedPairInteractionEvent_orientedDocking_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510OrientedJoinedPairDocking
      family relabeling pair)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactJoinedPairInteractionEvent truncated target
        (family target) z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source
        (family source)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            (family source).ambient (family target).ambient) z0) pair := by
  cases docking with
  | aligned docking =>
      exact ⟨definition57ExactJoinedPairInteractionEvent_dockingMapInv
          docking hequivariant hcovariant z0,
        definition57ExactJoinedPairInteractionEvent_dockingMap
          docking hequivariant hcovariant z0⟩
  | swapped docking =>
      exact definition57ExactJoinedPairInteractionEvent_swappedDocking_iff
        docking hequivariant hcovariant z0

set_option maxHeartbeats 1000000 in
/-- Assemble permuted ambient coherence from cluster docking and an oriented
joined-pair docking family.  The overlap-order clause remains a theorem of
partial-dynamics relabel covariance. -/
theorem Definition57ExactEquation510PermutedAmbientCoherenceBoundary.of_orientedDocking
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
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
      Definition57ExactEquation510OrientedJoinedPairDocking
        family relabeling pair) :
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary
      truncated family where
  cluster_event_iff relabeling cluster z0 :=
    (clusterDocking relabeling cluster).cluster_event_iff hcovariant z0
  pair_event_iff relabeling pair z0 :=
    definition57ExactJoinedPairInteractionEvent_orientedDocking_iff
      (pairDocking relabeling pair) hequivariant hcovariant z0
  order_event_iff relabeling z0 :=
    definition57ExactCertifiedOverlapOrderEvent_relabel_iff hcovariant
      relabeling _ _ z0

end

end Boltzmann.HardSphere
