module

public import Boltzmann.HardSphere.ExactPenroseEquation510BoundedDomain
public import Boltzmann.HardSphere.ExactPenroseEquation510LocalGoverningEquivariance
public import Boltzmann.HardSphere.ExactPenroseEquation510OrderTransport

/-!
# Endpoint-local docking for bounded equation (5.10)

The legacy equation-(5.10) docking interfaces are indexed by a boundary family
over every one-layer molecule.  At fixed ambient particle number `N`, the
paper-correct domain instead consists of bounded-label molecules.  This module
therefore restates the docking data for two explicit endpoint boundaries.

Cluster docking derives target-event iff pulled-source-event from
dynamics relabel covariance.  Aligned and swapped joined-pair docking derive
the same direction from the local Definition-5.3 governing-value boundary and
dynamics relabel covariance; the oriented sum handles both orders of an
intrinsically unordered joined-pair presentation.  The final assembler
constructs the bounded permuted ambient coherence boundary from those
endpoint-local data.

No event equivalence is stored in docking data, no assembled coherence is
assumed, and no inhabitant of docking, deletion, or a normal-form criterion is
constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Endpoint-local cluster docking data.  The isomorphism runs from the
source reconstructed cluster molecule to the transported target reconstructed
cluster molecule; the particle-set and line-label fields certify the induced
ambient permutation in that same direction. -/
structure Definition57ExactEquation510ClusterMoleculeDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule) where
  iso : MoleculeDataIso
    (sourceBoundary.clusters.molecule cluster).data
    (targetBoundary.clusters.molecule
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).data
  particleSet_eq :
    (targetBoundary.clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule cluster).particleSet
  label_eq : ∀ line,
    ((targetBoundary.clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient
        ((sourceBoundary.clusters.molecule cluster).lineLabelEquiv line).1

/-- Endpoint-local cluster event transport.  Explicit dynamics
relabel covariance proves that the target event at `z0` is equivalent to the
source event at the configuration pulled back by the induced permutation. -/
theorem Definition57ExactEquation510ClusterMoleculeDockingAt.cluster_event_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDockingAt
      sourceBoundary targetBoundary relabeling cluster)
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (z0 : Definition51FullConfiguration d N) :
    Definition53TruncatedMoleculeEvent truncated
        (targetBoundary.clusters.molecule
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)) z0 ↔
      Definition53TruncatedMoleculeEvent truncated
        (sourceBoundary.clusters.molecule cluster)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceBoundary.ambient targetBoundary.ambient)
          z0) := by
  have hlabel' : ∀ line :
      (targetBoundary.clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceBoundary.ambient targetBoundary.ambient)
          (sourceBoundary.clusters.molecule cluster)).lineLabelEquiv
        (docking.iso.symm.incidenceIso.lineEquiv line)).1 =
      ((targetBoundary.clusters.molecule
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
      (first := targetBoundary.clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster))
      (second := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule cluster))
      docking.iso.symm docking.particleSet_eq.symm hlabel' z0 h
    exact (definition53TruncatedMoleculeEvent_relabel hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule cluster) z0).mp h1
  · intro h
    have h1 := (definition53TruncatedMoleculeEvent_relabel hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule cluster) z0).mpr h
    exact definition53TruncatedMoleculeEvent_isoMap
      (first := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule cluster))
      (second := targetBoundary.clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster))
      docking.iso docking.particleSet_eq docking.label_eq z0 h1

/-- Cast endpoint-local cluster docking along an identified target cluster
index, preserving the source-to-target direction of the molecule isomorphism. -/
def Definition57ExactEquation510ClusterMoleculeDockingAt.isoToTarget
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDockingAt
      sourceBoundary targetBoundary relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    MoleculeDataIso
      (sourceBoundary.clusters.molecule cluster).data
      (targetBoundary.clusters.molecule targetCluster).data :=
  moleculeDataIsoCastTarget
    (congrArg (fun current => (targetBoundary.clusters.molecule current).data)
      hcluster)
    docking.iso


/-- The target-cast cluster isomorphism retains the induced-permutation
particle-set certificate. -/
theorem Definition57ExactEquation510ClusterMoleculeDockingAt.isoToTarget_particleSet_eq
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDockingAt
      sourceBoundary targetBoundary relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    (targetBoundary.clusters.molecule targetCluster).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule cluster).particleSet := by
  subst targetCluster
  exact docking.particleSet_eq


/-- The target-cast cluster isomorphism retains the induced-permutation
line-label certificate. -/
theorem Definition57ExactEquation510ClusterMoleculeDockingAt.isoToTarget_label_eq
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDockingAt
      sourceBoundary targetBoundary relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    ∀ line,
      ((targetBoundary.clusters.molecule targetCluster).lineLabelEquiv
        ((docking.isoToTarget targetCluster hcluster).incidenceIso.lineEquiv
          line)).1 =
        definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient
          ((sourceBoundary.clusters.molecule cluster).lineLabelEquiv
            line).1 := by
  subst targetCluster
  exact docking.label_eq


/-- Endpoint-local aligned joined-pair docking data.  The first and second
source presentation endpoints map respectively to the first and second target
presentation endpoints.  Each endpoint carries an isomorphism, particle-set
certificate, label certificate, and distinguished-edge certificate. -/
structure Definition57ExactEquation510JoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  firstIso : MoleculeDataIso
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1).data
    (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data
  first_particleSet_eq :
    (targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1).particleSet
  first_label_eq : ∀ line,
    ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).first.1).lineLabelEquiv
      (firstIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient
        (((sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1).lineLabelEquiv
          line)).1
  firstEdge_eq :
    (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      firstIso.incidenceIso.edgeEquiv
        (sourceBoundary.joinedPair pair).firstEdge
  secondIso : MoleculeDataIso
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1).data
    (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data
  second_particleSet_eq :
    (targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).second.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1).particleSet
  second_label_eq : ∀ line,
    ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).second.1).lineLabelEquiv
      (secondIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient
        (((sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1).lineLabelEquiv
          line)).1
  secondEdge_eq :
    (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      secondIso.incidenceIso.edgeEquiv
        (sourceBoundary.joinedPair pair).secondEdge


set_option maxHeartbeats 1000000 in
/-- Transport an aligned joined-pair event from the pulled-back source
configuration to the target configuration.  Dynamics covariance and the
local governing-value boundary are explicit premises. -/
theorem definition57ExactJoinedPairInteractionEvent_dockingMapAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510JoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated source
      sourceBoundary
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient) z0) pair) :
    Definition57ExactJoinedPairInteractionEvent truncated target
      targetBoundary z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) := by
  obtain ⟨wit⟩ := h
  refine ⟨⟨definition57FixedInteractionContext_isoMap
      (first := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1))
      (second := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1))
      (first' := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second' := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      docking.firstIso
      docking.first_particleSet_eq docking.first_label_eq
      docking.secondIso docking.second_particleSet_eq
      docking.second_label_eq z0
      (definition57FixedInteractionContext_relabelInv hcovariant
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1)
        z0 wit.context), ?_⟩⟩
  rw [docking.firstEdge_eq, docking.secondEdge_eq]
  exact (definition53EdgeInteraction_isoMap_iff_of_localGoverningEquivariance
    hcovariant boundary
    (first := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1))
    (first' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (second' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    docking.firstIso
    docking.first_particleSet_eq docking.first_label_eq docking.secondIso
    docking.second_particleSet_eq docking.second_label_eq z0
    (definition57FixedInteractionContext_relabelInv hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1)
      z0 wit.context)
    (sourceBoundary.joinedPair pair).firstEdge
    (sourceBoundary.joinedPair pair).secondEdge).mpr
    ((definition53EdgeInteraction_inducedRelabelInv_iff_of_localGoverningEquivariance
      hcovariant boundary relabeling sourceBoundary.ambient
      targetBoundary.ambient
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1)
      z0 wit.context
      (sourceBoundary.joinedPair pair).firstEdge
      (sourceBoundary.joinedPair pair).secondEdge).mpr
      wit.interaction)


set_option maxHeartbeats 1000000 in
/-- Transport an aligned joined-pair event from the target configuration
back to the pulled-back source configuration.  Dynamics covariance and the
local governing-value boundary are explicit premises. -/
theorem definition57ExactJoinedPairInteractionEvent_dockingMapInvAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510JoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated target
      targetBoundary z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)) :
    Definition57ExactJoinedPairInteractionEvent truncated source
      sourceBoundary
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient) z0) pair := by
  obtain ⟨wit⟩ := h
  have hlabel₁' : ∀ line : (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso
          pair)).first.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1)).lineLabelEquiv
        (docking.firstIso.symm.incidenceIso.lineEquiv line)).1 =
      ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).first.1).lineLabelEquiv line).1 := by
    intro line
    have hval := docking.first_label_eq
      (docking.firstIso.symm.incidenceIso.lineEquiv line)
    rw [show docking.firstIso.incidenceIso.lineEquiv
        (docking.firstIso.symm.incidenceIso.lineEquiv line) = line from
      docking.firstIso.incidenceIso.lineEquiv.apply_symm_apply line]
      at hval
    exact hval.symm
  have hlabel₂' : ∀ line : (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso
          pair)).second.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1)).lineLabelEquiv
        (docking.secondIso.symm.incidenceIso.lineEquiv line)).1 =
      ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).second.1).lineLabelEquiv line).1 := by
    intro line
    have hval := docking.second_label_eq
      (docking.secondIso.symm.incidenceIso.lineEquiv line)
    rw [show docking.secondIso.incidenceIso.lineEquiv
        (docking.secondIso.symm.incidenceIso.lineEquiv line) = line from
      docking.secondIso.incidenceIso.lineEquiv.apply_symm_apply line]
      at hval
    exact hval.symm
  have hedge₁ : docking.firstIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      (sourceBoundary.joinedPair pair).firstEdge := by
    rw [docking.firstEdge_eq]
    exact docking.firstIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hedge₂ : docking.secondIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      (sourceBoundary.joinedPair pair).secondEdge := by
    rw [docking.secondEdge_eq]
    exact docking.secondIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hint :=
    (definition53EdgeInteraction_isoMap_iff_of_localGoverningEquivariance
    hcovariant boundary
    (first := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (second := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (first' := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1))
    (second' := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1))
    docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
    docking.secondIso.symm docking.second_particleSet_eq.symm hlabel₂'
    z0 wit.context
    (targetBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).firstEdge
    (targetBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).secondEdge).mpr
    wit.interaction
  refine ⟨⟨definition57FixedInteractionContext_relabel hcovariant
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      sourceBoundary.ambient targetBoundary.ambient)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1)
    z0
    (definition57FixedInteractionContext_isoMap
      (first := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (first' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1))
      docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
      docking.secondIso.symm docking.second_particleSet_eq.symm hlabel₂'
      z0 wit.context), ?_⟩⟩
  rw [← hedge₁, ← hedge₂]
  exact
    (definition53EdgeInteraction_inducedRelabel_iff_of_localGoverningEquivariance
    hcovariant boundary relabeling sourceBoundary.ambient
    targetBoundary.ambient
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1)
    z0
    (definition57FixedInteractionContext_isoMap
      (first := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (first' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1))
      docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
      docking.secondIso.symm docking.second_particleSet_eq.symm
      hlabel₂' z0 wit.context)
    (docking.firstIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge)
    (docking.secondIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge)).mpr hint



/-- Endpoint-local swapped joined-pair docking data.  The source first
endpoint maps to the target second endpoint and the source second endpoint maps
to the target first endpoint.  All eight endpoint certificates retain this
crossed orientation. -/
structure Definition57ExactEquation510SwappedJoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  sourceFirstIso : MoleculeDataIso
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1).data
    (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data
  sourceFirst_particleSet_eq :
    (targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1).particleSet
  sourceFirst_label_eq : ∀ line,
    ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1).lineLabelEquiv
      (sourceFirstIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient
        (((sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1).lineLabelEquiv line)).1
  sourceFirstEdge_eq :
    (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      sourceFirstIso.incidenceIso.edgeEquiv
        (sourceBoundary.joinedPair pair).firstEdge
  sourceSecondIso : MoleculeDataIso
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1).data
    (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data
  sourceSecond_particleSet_eq :
    (targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient)
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1).particleSet
  sourceSecond_label_eq : ∀ line,
    ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).lineLabelEquiv
      (sourceSecondIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        sourceBoundary.ambient targetBoundary.ambient
        (((sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1).lineLabelEquiv line)).1
  sourceSecondEdge_eq :
    (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      sourceSecondIso.incidenceIso.edgeEquiv
        (sourceBoundary.joinedPair pair).secondEdge


set_option maxHeartbeats 1000000 in
/-- Transport a swapped joined-pair event from the pulled-back source
configuration to the target configuration.  The transported context and edges
are swapped only after applying dynamics covariance and the corresponding
local governing-value transport laws. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDockingMapAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated source
      sourceBoundary
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient) z0) pair) :
    Definition57ExactJoinedPairInteractionEvent truncated target
      targetBoundary z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) := by
  obtain ⟨wit⟩ := h
  let sigma := definition57ExactEquation510InducedAmbientPermutation
    relabeling sourceBoundary.ambient targetBoundary.ambient
  let relabeledContext := definition57FixedInteractionContext_relabelInv
    hcovariant sigma
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1)
    z0 wit.context
  let crossedContext := definition57FixedInteractionContext_isoMap
    (first := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1))
    (first' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    docking.sourceFirstIso docking.sourceFirst_particleSet_eq
    docking.sourceFirst_label_eq docking.sourceSecondIso
    docking.sourceSecond_particleSet_eq docking.sourceSecond_label_eq
    z0 relabeledContext
  refine ⟨⟨definition57FixedInteractionContext_swap crossedContext, ?_⟩⟩
  apply
    (definition53EdgeInteraction_swap_iff_of_localGoverningEquivariance
    hcovariant boundary crossedContext
    (targetBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).secondEdge
    (targetBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).firstEdge).mpr
  rw [docking.sourceFirstEdge_eq, docking.sourceSecondEdge_eq]
  exact (definition53EdgeInteraction_isoMap_iff_of_localGoverningEquivariance
    hcovariant boundary
    (first := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1))
    (first' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second' := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    docking.sourceFirstIso docking.sourceFirst_particleSet_eq
    docking.sourceFirst_label_eq docking.sourceSecondIso
    docking.sourceSecond_particleSet_eq docking.sourceSecond_label_eq
    z0 relabeledContext
    (sourceBoundary.joinedPair pair).firstEdge
    (sourceBoundary.joinedPair pair).secondEdge).mpr
    ((definition53EdgeInteraction_inducedRelabelInv_iff_of_localGoverningEquivariance
      hcovariant boundary relabeling sourceBoundary.ambient
      targetBoundary.ambient
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1)
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1)
      z0 wit.context
      (sourceBoundary.joinedPair pair).firstEdge
      (sourceBoundary.joinedPair pair).secondEdge).mpr
      wit.interaction)


set_option maxHeartbeats 1000000 in
/-- Transport a swapped joined-pair event from the target configuration
back to the pulled-back source configuration, using explicit dynamics
covariance and the local governing-value boundary. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDockingMapInvAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated target
      targetBoundary z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)) :
    Definition57ExactJoinedPairInteractionEvent truncated source
      sourceBoundary
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceBoundary.ambient targetBoundary.ambient) z0) pair := by
  obtain ⟨wit⟩ := h
  let sigma := definition57ExactEquation510InducedAmbientPermutation
    relabeling sourceBoundary.ambient targetBoundary.ambient
  have hlabelFirst : ∀ line : (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule sigma
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1)).lineLabelEquiv
        (docking.sourceFirstIso.symm.incidenceIso.lineEquiv line)).1 =
      ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1).lineLabelEquiv
        line).1 := by
    intro line
    have hval := docking.sourceFirst_label_eq
      (docking.sourceFirstIso.symm.incidenceIso.lineEquiv line)
    rw [show docking.sourceFirstIso.incidenceIso.lineEquiv
        (docking.sourceFirstIso.symm.incidenceIso.lineEquiv line) = line from
      docking.sourceFirstIso.incidenceIso.lineEquiv.apply_symm_apply line]
      at hval
    exact hval.symm
  have hlabelSecond : ∀ line : (targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule sigma
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1)).lineLabelEquiv
        (docking.sourceSecondIso.symm.incidenceIso.lineEquiv line)).1 =
      ((targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).lineLabelEquiv
        line).1 := by
    intro line
    have hval := docking.sourceSecond_label_eq
      (docking.sourceSecondIso.symm.incidenceIso.lineEquiv line)
    rw [show docking.sourceSecondIso.incidenceIso.lineEquiv
        (docking.sourceSecondIso.symm.incidenceIso.lineEquiv line) = line from
      docking.sourceSecondIso.incidenceIso.lineEquiv.apply_symm_apply line]
      at hval
    exact hval.symm
  have hedgeFirst : docking.sourceFirstIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      (sourceBoundary.joinedPair pair).firstEdge := by
    rw [docking.sourceFirstEdge_eq]
    exact docking.sourceFirstIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hedgeSecond : docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      (sourceBoundary.joinedPair pair).secondEdge := by
    rw [docking.sourceSecondEdge_eq]
    exact docking.sourceSecondIso.incidenceIso.edgeEquiv.symm_apply_apply _
  let swappedTargetContext :=
    definition57FixedInteractionContext_swap wit.context
  have swappedTargetInteraction : Definition53EdgeInteraction
      swappedTargetContext.toDefinition53InteractionContext
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge :=
    (definition53EdgeInteraction_swap_iff_of_localGoverningEquivariance
      hcovariant boundary wit.context
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge).mpr
      wit.interaction
  let pulledContext := definition57FixedInteractionContext_isoMap
    (first := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second := targetBoundary.clusters.molecule
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (first' := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).first.1))
    (second' := definition53RelabelOneLayerCMolecule sigma
      (sourceBoundary.clusters.molecule
        (sourceBoundary.joinedPair pair).second.1))
    docking.sourceFirstIso.symm
    docking.sourceFirst_particleSet_eq.symm hlabelFirst
    docking.sourceSecondIso.symm
    docking.sourceSecond_particleSet_eq.symm hlabelSecond
    z0 swappedTargetContext
  have pulledInteraction : Definition53EdgeInteraction
      pulledContext.toDefinition53InteractionContext
      (docking.sourceFirstIso.symm.incidenceIso.edgeEquiv
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).secondEdge)
      (docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).firstEdge) :=
    (definition53EdgeInteraction_isoMap_iff_of_localGoverningEquivariance
      hcovariant boundary
      (first := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (second := targetBoundary.clusters.molecule
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (first' := definition53RelabelOneLayerCMolecule sigma
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule sigma
        (sourceBoundary.clusters.molecule
          (sourceBoundary.joinedPair pair).second.1))
      docking.sourceFirstIso.symm
      docking.sourceFirst_particleSet_eq.symm hlabelFirst
      docking.sourceSecondIso.symm
      docking.sourceSecond_particleSet_eq.symm hlabelSecond
      z0 swappedTargetContext
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge).mpr
      swappedTargetInteraction
  refine ⟨⟨definition57FixedInteractionContext_relabel hcovariant sigma
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1)
    z0 pulledContext, ?_⟩⟩
  rw [← hedgeFirst, ← hedgeSecond]
  exact
    (definition53EdgeInteraction_inducedRelabel_iff_of_localGoverningEquivariance
    hcovariant boundary relabeling sourceBoundary.ambient
    targetBoundary.ambient
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).first.1)
    (sourceBoundary.clusters.molecule
      (sourceBoundary.joinedPair pair).second.1)
    z0 pulledContext
    (docking.sourceFirstIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge)
    (docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge)).mpr
    pulledInteraction


/-- The two swapped event transports give target-event iff pulled-source-
event, without storing event equivalence in the docking data. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDocking_iff_at
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactJoinedPairInteractionEvent truncated target
        targetBoundary z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source
        sourceBoundary
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceBoundary.ambient targetBoundary.ambient) z0) pair :=
  ⟨definition57ExactJoinedPairInteractionEvent_swappedDockingMapInvAt
      docking hcovariant boundary z0,
    definition57ExactJoinedPairInteractionEvent_swappedDockingMapAt
      docking hcovariant boundary z0⟩


/-- The exact presentation dichotomy for endpoint-local joined-pair
docking: either aligned or swapped. -/
inductive Definition57ExactEquation510OrientedJoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  | aligned : Definition57ExactEquation510JoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair →
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        sourceBoundary targetBoundary relabeling pair
  | swapped : Definition57ExactEquation510SwappedJoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair →
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        sourceBoundary targetBoundary relabeling pair

/-- Oriented endpoint-local docking proves target-event iff pulled-source-
event in either presentation branch.  Dynamics covariance and the local
governing-value boundary remain explicit. -/
theorem definition57ExactJoinedPairInteractionEvent_orientedDocking_iff_at
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510OrientedJoinedPairDockingAt
      sourceBoundary targetBoundary relabeling pair)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactJoinedPairInteractionEvent truncated target
        targetBoundary z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source
        sourceBoundary
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            sourceBoundary.ambient targetBoundary.ambient) z0) pair := by
  cases docking with
  | aligned docking =>
      exact ⟨definition57ExactJoinedPairInteractionEvent_dockingMapInvAt
          docking hcovariant boundary z0,
        definition57ExactJoinedPairInteractionEvent_dockingMapAt
          docking hcovariant boundary z0⟩
  | swapped docking =>
      exact definition57ExactJoinedPairInteractionEvent_swappedDocking_iff_at
        docking hcovariant boundary z0

/-- Assemble bounded permuted ambient coherence from endpoint-local
cluster and oriented pair docking.  Cluster and order transport use the
explicit dynamics covariance `hcovariant`; pair transport additionally uses
the local governing-value boundary.  No coherence field is assumed by either
docking structure. -/
theorem
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary.of_orientedDockingAt
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily N ell}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (boundary : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (clusterDocking : ∀
      {source target : Definition57BoundedOneLayerMolecule N ell}
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (cluster : Definition57ExactCluster source.1.molecule),
      Definition57ExactEquation510ClusterMoleculeDockingAt
        (family source) (family target) relabeling cluster)
    (pairDocking : ∀
      {source target : Definition57BoundedOneLayerMolecule N ell}
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (pair : Definition57ExactJoinedClusterEdgePair source.1),
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        (family source) (family target) relabeling pair) :
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
      truncated family where
  cluster_event_iff relabeling cluster z0 :=
    (clusterDocking relabeling cluster).cluster_event_iff hcovariant z0
  pair_event_iff relabeling pair z0 :=
    definition57ExactJoinedPairInteractionEvent_orientedDocking_iff_at
      (pairDocking relabeling pair) hcovariant boundary z0
  order_event_iff relabeling z0 :=
    definition57ExactCertifiedOverlapOrderEvent_relabel_iff hcovariant
      relabeling _ _ z0

/-- Two endpoint presentations of the same transported unordered joined
pair are either aligned or swapped. -/
theorem definition57ExactJoinedPairPresentation_aligned_or_swapped_at
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) :
    let sourcePresentation := sourceBoundary.joinedPair pair
    let targetPresentation := targetBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)
    (targetPresentation.first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.first ∧
      targetPresentation.second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.second) ∨
    (targetPresentation.first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.second ∧
      targetPresentation.second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.first) := by
  dsimp only
  apply Sym2.eq_iff.mp
  calc
    Sym2.mk
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first
        (targetBoundary.joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair).1 :=
      (targetBoundary.joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).pair_eq.symm
    _ = Sym2.map
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso)
        pair.1 := rfl
    _ = Sym2.map
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso)
        (Sym2.mk (sourceBoundary.joinedPair pair).first
          (sourceBoundary.joinedPair pair).second) := by
      rw [← (sourceBoundary.joinedPair pair).pair_eq]
    _ = Sym2.mk
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          (sourceBoundary.joinedPair pair).first)
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          (sourceBoundary.joinedPair pair).second) := by
      rw [Sym2.map_mk]

end

end Boltzmann.HardSphere
