import Boltzmann.HardSphere.ExactPenroseEquation510ClusterDocking

/-!
# Joined-pair docking for the permuted coherence boundary

The joined-pair clause of the permuted ambient coherence boundary
compares the interaction event of the target boundary at a transported
pair index with the source event at the configuration pulled back
through the induced ambient permutation.  This module isolates the
presentation-level docking data for one relabeling and one joined pair:
molecule-data isomorphisms between the two presented cluster molecules
whose particle sets and labels realize the induced permutation, together
with the alignment of the presented edges.

The docking data asserts the aligned form of the two presentations — the
target presentation's first and second cluster edges correspond to the
source presentation's in order.  A presentation choosing the opposite
order of the same unordered pair is not covered; handling that swap
would additionally require the symmetry of the edge-interaction relation
in its two edges, which is not developed here.  Given the docking data,
the source interaction event at the pulled-back configuration transports
to the target event by composing the inverse relabel transport of the
interaction context with its isomorphism transport.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Docking data for one relabeling and one joined cluster-edge pair of
a uniform carrier boundary family: the two presented cluster molecules
correspond by molecule-data isomorphisms whose particle sets and labels
realize the induced ambient permutation, and the presented edges align
through the isomorphisms. -/
structure Definition57ExactEquation510JoinedPairDocking
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  firstIso : MoleculeDataIso
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1).data
    ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data
  first_particleSet_eq :
    ((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1).particleSet
  first_label_eq : ∀ line,
    (((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).first.1).lineLabelEquiv
      (firstIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient
        ((((family source).clusters.molecule
          ((family source).joinedPair pair).first.1).lineLabelEquiv
          line)).1
  firstEdge_eq :
    ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      firstIso.incidenceIso.edgeEquiv
        ((family source).joinedPair pair).firstEdge
  secondIso : MoleculeDataIso
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1).data
    ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data
  second_particleSet_eq :
    ((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).second.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1).particleSet
  second_label_eq : ∀ line,
    (((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso
            pair)).second.1).lineLabelEquiv
      (secondIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient
        ((((family source).clusters.molecule
          ((family source).joinedPair pair).second.1).lineLabelEquiv
          line)).1
  secondEdge_eq :
    ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      secondIso.incidenceIso.edgeEquiv
        ((family source).joinedPair pair).secondEdge

set_option maxHeartbeats 1000000 in
/-- Under relabel covariance and rule equivariance, the joined-pair
docking data transports the source interaction event at the pulled-back
configuration to the target event: the witness context rides the inverse
relabel transport followed by the isomorphism transport, and the
interaction clause transfers along the corresponding edge-interaction
ladders. -/
theorem definition57ExactJoinedPairInteractionEvent_dockingMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510JoinedPairDocking family
      relabeling pair)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated source
      (family source)
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient) z0) pair) :
    Definition57ExactJoinedPairInteractionEvent truncated target
      (family target) z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) := by
  obtain ⟨wit⟩ := h
  refine ⟨⟨definition57FixedInteractionContext_isoMap
      (first := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1))
      (second := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1))
      (first' := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second' := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      docking.firstIso
      docking.first_particleSet_eq docking.first_label_eq
      docking.secondIso docking.second_particleSet_eq
      docking.second_label_eq z0
      (definition57FixedInteractionContext_relabelInv hcovariant
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1)
        z0 wit.context), ?_⟩⟩
  rw [docking.firstEdge_eq, docking.secondEdge_eq]
  exact (definition53EdgeInteraction_isoMap_iff
    (first := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1))
    (first' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (second' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    docking.firstIso
    docking.first_particleSet_eq docking.first_label_eq docking.secondIso
    docking.second_particleSet_eq docking.second_label_eq z0
    (definition57FixedInteractionContext_relabelInv hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1)
      z0 wit.context)
    hequivariant
    ((family source).joinedPair pair).firstEdge
    ((family source).joinedPair pair).secondEdge).mpr
    ((definition53EdgeInteraction_relabelInv_iff hequivariant hcovariant
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1)
      z0 wit.context
      ((family source).joinedPair pair).firstEdge
      ((family source).joinedPair pair).secondEdge).mpr
      wit.interaction)

set_option maxHeartbeats 1000000 in
/-- The inverse direction: under relabel covariance and rule
equivariance, the joined-pair docking data transports the target
interaction event back to the source event at the pulled-back
configuration, composing the inverse isomorphism transport with the
forward relabel transport of the interaction context. -/
theorem definition57ExactJoinedPairInteractionEvent_dockingMapInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510JoinedPairDocking family
      relabeling pair)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactJoinedPairInteractionEvent truncated target
      (family target) z0
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)) :
    Definition57ExactJoinedPairInteractionEvent truncated source
      (family source)
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient) z0) pair := by
  obtain ⟨wit⟩ := h
  have hlabel₁' : ∀ line : ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso
          pair)).first.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1)).lineLabelEquiv
        (docking.firstIso.symm.incidenceIso.lineEquiv line)).1 =
      (((family target).clusters.molecule
        ((family target).joinedPair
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
  have hlabel₂' : ∀ line : ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso
          pair)).second.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1)).lineLabelEquiv
        (docking.secondIso.symm.incidenceIso.lineEquiv line)).1 =
      (((family target).clusters.molecule
        ((family target).joinedPair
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
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      ((family source).joinedPair pair).firstEdge := by
    rw [docking.firstEdge_eq]
    exact docking.firstIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hedge₂ : docking.secondIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      ((family source).joinedPair pair).secondEdge := by
    rw [docking.secondEdge_eq]
    exact docking.secondIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hint := (definition53EdgeInteraction_isoMap_iff
    (first := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (second := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (first' := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1))
    (second' := definition53RelabelOneLayerCMolecule
      (definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1))
    docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
    docking.secondIso.symm docking.second_particleSet_eq.symm hlabel₂'
    z0 wit.context hequivariant
    ((family target).joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).firstEdge
    ((family target).joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).secondEdge).mpr
    wit.interaction
  refine ⟨⟨definition57FixedInteractionContext_relabel hcovariant
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (family source).ambient (family target).ambient)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1)
    z0
    (definition57FixedInteractionContext_isoMap
      (first := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (first' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1))
      docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
      docking.secondIso.symm docking.second_particleSet_eq.symm hlabel₂'
      z0 wit.context), ?_⟩⟩
  rw [← hedge₁, ← hedge₂]
  exact (definition53EdgeInteraction_relabel_iff hequivariant hcovariant
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      (family source).ambient (family target).ambient)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1)
    z0
    (definition57FixedInteractionContext_isoMap
      (first := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (second := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (first' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule
        (definition57ExactEquation510InducedAmbientPermutation
          relabeling (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1))
      docking.firstIso.symm docking.first_particleSet_eq.symm hlabel₁'
      docking.secondIso.symm docking.second_particleSet_eq.symm
      hlabel₂' z0 wit.context)
    (docking.firstIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge)
    (docking.secondIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge)).mpr hint

/-- Assemble the permuted ambient coherence boundary from relabel
covariance, rule equivariance, per-relabeling cluster and joined-pair
docking data, and the remaining overlap-order clause.  The cluster and
joined-pair clauses are derived; only the order clause stays a
premise. -/
theorem Definition57ExactEquation510PermutedAmbientCoherenceBoundary.of_fullDocking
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
      Definition57ExactEquation510JoinedPairDocking family relabeling
        pair)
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
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary
      truncated family where
  cluster_event_iff relabeling cluster z0 :=
    (clusterDocking relabeling cluster).cluster_event_iff hcovariant z0
  pair_event_iff relabeling pair z0 :=
    ⟨fun h => definition57ExactJoinedPairInteractionEvent_dockingMapInv
      (pairDocking relabeling pair) hequivariant hcovariant z0 h,
    fun h => definition57ExactJoinedPairInteractionEvent_dockingMap
      (pairDocking relabeling pair) hequivariant hcovariant z0 h⟩
  order_event_iff relabeling z0 := order_event_iff relabeling z0

end

end Boltzmann.HardSphere
