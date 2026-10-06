module

public import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Cluster-molecule docking for the permuted coherence boundary

The permuted ambient coherence boundary compares the truncated cluster
event of a target cluster molecule with the source event at the
configuration pulled back through the induced ambient permutation.  This
module isolates the carrier-level docking data that reduces the cluster
clause to the relabel covariance of the partial dynamics: a molecule-data
isomorphism between the source and target cluster molecules whose
particle set and label data realize the induced permutation.  Given the
docking data, the cluster clause follows by composing the relabeling step
of the truncated molecule event with its isomorphism transport.

The docking data itself remains a named premise at an arbitrary family:
discharging it at the canonical family requires the compatibility of the
per-molecule global-deletion choices with the relabeling, which is not
constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Docking data for one relabeling and one cluster of a uniform carrier
boundary family: the target cluster molecule is, up to a molecule-data
isomorphism, the source cluster molecule relabeled along the induced
ambient permutation — the particle set is the permuted image and the
line labels intertwine the permutation through the isomorphism. -/
structure Definition57ExactEquation510ClusterMoleculeDocking
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule) where
  iso : MoleculeDataIso
    ((family source).clusters.molecule cluster).data
    ((family target).clusters.molecule
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).data
  particleSet_eq :
    ((family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule cluster).particleSet
  label_eq : ∀ line,
    (((family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient
        ((((family source).clusters.molecule cluster).lineLabelEquiv
          line)).1

/-- The cluster clause of the permuted coherence boundary follows from
the docking data and the relabel covariance of the partial dynamics:
relabel the source cluster molecule along the induced permutation, then
transport the truncated event across the docking isomorphism. -/
theorem Definition57ExactEquation510ClusterMoleculeDocking.cluster_event_iff
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDocking family
      relabeling cluster)
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (z0 : Definition51FullConfiguration d N) :
    Definition53TruncatedMoleculeEvent truncated
        ((family target).clusters.molecule
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)) z0 ↔
      Definition53TruncatedMoleculeEvent truncated
        ((family source).clusters.molecule cluster)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0) := by
  have hlabel' : ∀ line :
      ((family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          ((family source).clusters.molecule cluster)).lineLabelEquiv
        (docking.iso.symm.incidenceIso.lineEquiv line)).1 =
      (((family target).clusters.molecule
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)).lineLabelEquiv line).1 := by
    intro line
    have hval := docking.label_eq
      (docking.iso.symm.incidenceIso.lineEquiv line)
    rw [show docking.iso.incidenceIso.lineEquiv
        (docking.iso.symm.incidenceIso.lineEquiv line) = line from
      docking.iso.incidenceIso.lineEquiv.apply_symm_apply line] at hval
    exact hval.symm
  constructor
  · intro h
    have h1 := definition53TruncatedMoleculeEvent_isoMap
      (first := (family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster))
      (second := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule cluster))
      docking.iso.symm docking.particleSet_eq.symm hlabel' z0 h
    exact (definition53TruncatedMoleculeEvent_relabel hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule cluster) z0).mp h1
  · intro h
    have h1 := (definition53TruncatedMoleculeEvent_relabel hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule cluster) z0).mpr h
    exact definition53TruncatedMoleculeEvent_isoMap
      (first := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule cluster))
      (second := (family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster))
      docking.iso docking.particleSet_eq docking.label_eq z0 h1

/-- Assemble the permuted ambient coherence boundary from relabel
covariance, per-relabeling docking data, and the two remaining event
clauses.  The cluster clause is derived; the joined-pair and
overlap-order clauses stay as premises. -/
theorem Definition57ExactEquation510PermutedAmbientCoherenceBoundary.of_docking
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (docking : ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (cluster : Definition57ExactCluster source.molecule),
      Definition57ExactEquation510ClusterMoleculeDocking family
        relabeling cluster)
    (pair_event_iff : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source)
      (z0 : Definition51FullConfiguration d N),
      Definition57ExactJoinedPairInteractionEvent truncated target
          (family target) z0
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair) ↔
        Definition57ExactJoinedPairInteractionEvent truncated source
          (family source)
          (definition51RelabelFullConfiguration
            (definition57ExactEquation510InducedAmbientPermutation
              relabeling (family source).ambient (family target).ambient)
            z0) pair)
    (order_event_iff : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (z0 : Definition51FullConfiguration d N),
      Definition57ExactCertifiedOverlapOrderEvent truncated target
          (family target).ambient z0 ↔
        Definition57ExactCertifiedOverlapOrderEvent truncated source
          (family source).ambient
          (definition51RelabelFullConfiguration
            (definition57ExactEquation510InducedAmbientPermutation
              relabeling (family source).ambient (family target).ambient)
            z0)) :
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary truncated
      family where
  cluster_event_iff relabeling cluster z0 :=
    (docking relabeling cluster).cluster_event_iff hcovariant z0
  pair_event_iff := pair_event_iff
  order_event_iff := order_event_iff

end

end Boltzmann.HardSphere
