module

public import Boltzmann.HardSphere.ExactPenroseEquation510PairDocking
public import Boltzmann.HardSphere.InteractionIndicatorsSwapMolecule

/-!
# Swapped joined-pair docking for equation (5.10)

The exact joined-pair carrier is intrinsically an unordered `Sym2` index,
while each carrier boundary chooses an ordered first/second presentation of
that index.  Transporting the unordered index therefore permits two exact
presentation branches.  The aligned branch is handled by
`Definition57ExactEquation510JoinedPairDocking`; this file handles the other
branch, in which the source first endpoint corresponds to the target second
endpoint and the source second endpoint corresponds to the target first.

This is a proved swap symmetry, not an assumption that independently chosen
presentations align.  The docking structure below contains the same physical
isomorphism, particle-set, label, and edge data as the aligned structure, with
the target slots reversed.  The Definition-5.3 interaction context is first
transported across relabeling and molecule isomorphisms, then reversed using
`definition53EdgeInteraction_swap_iff`.  Both event directions are derived,
giving the target-event/pulled-source-event equivalence required by the
permuted coherence boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

namespace Definition57ExactJoinedPairCarrierRealization

/-- Reverse the chosen ordered presentation of one intrinsically unordered
joined cluster-edge pair. -/
def swap
    {M : Definition57OneLayerMolecule ell}
    {clusters : Definition57ExactClusterReconstructionFamily N ell M}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (presentation : Definition57ExactJoinedPairCarrierRealization
      M clusters pair) :
    Definition57ExactJoinedPairCarrierRealization M clusters pair where
  first := presentation.second
  second := presentation.first
  clusters_ne := presentation.clusters_ne.symm
  pair_eq := presentation.pair_eq.trans Sym2.eq_swap
  joiningAtom := presentation.joiningAtom
  joiningAtom_eq := presentation.joiningAtom_eq
  firstEdge := presentation.secondEdge
  secondEdge := presentation.firstEdge
  firstEdge_eq := presentation.secondEdge_eq
  secondEdge_eq := presentation.firstEdge_eq

/-- The first endpoint of the reversed presentation is the original second
endpoint. -/
@[simp]
theorem swap_first
    {M : Definition57OneLayerMolecule ell}
    {clusters : Definition57ExactClusterReconstructionFamily N ell M}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (presentation : Definition57ExactJoinedPairCarrierRealization
      M clusters pair) :
    presentation.swap.first = presentation.second :=
  rfl

/-- The second endpoint of the reversed presentation is the original first
endpoint. -/
@[simp]
theorem swap_second
    {M : Definition57OneLayerMolecule ell}
    {clusters : Definition57ExactClusterReconstructionFamily N ell M}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (presentation : Definition57ExactJoinedPairCarrierRealization
      M clusters pair) :
    presentation.swap.second = presentation.first :=
  rfl

/-- The first reconstructed edge of the reversed presentation is the
original second reconstructed edge. -/
@[simp]
theorem swap_firstEdge
    {M : Definition57OneLayerMolecule ell}
    {clusters : Definition57ExactClusterReconstructionFamily N ell M}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (presentation : Definition57ExactJoinedPairCarrierRealization
      M clusters pair) :
    presentation.swap.firstEdge = presentation.secondEdge :=
  rfl

/-- The second reconstructed edge of the reversed presentation is the
original first reconstructed edge. -/
@[simp]
theorem swap_secondEdge
    {M : Definition57OneLayerMolecule ell}
    {clusters : Definition57ExactClusterReconstructionFamily N ell M}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (presentation : Definition57ExactJoinedPairCarrierRealization
      M clusters pair) :
    presentation.swap.secondEdge = presentation.firstEdge :=
  rfl

end Definition57ExactJoinedPairCarrierRealization

/-- Docking data for the branch in which the target boundary chose the
reverse ordered presentation of the transported unordered joined pair.

The source first molecule and edge dock to the target second slot, while the
source second molecule and edge dock to the target first slot.  No alignment
of independently chosen ordered presentations is asserted. -/
structure Definition57ExactEquation510SwappedJoinedPairDocking
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) where
  sourceFirstIso : MoleculeDataIso
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1).data
    ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data
  sourceFirst_particleSet_eq :
    ((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1).particleSet
  sourceFirst_label_eq : ∀ line,
    (((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1).lineLabelEquiv
      (sourceFirstIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient
        ((((family source).clusters.molecule
          ((family source).joinedPair pair).first.1).lineLabelEquiv line)).1
  sourceFirstEdge_eq :
    ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      sourceFirstIso.incidenceIso.edgeEquiv
        ((family source).joinedPair pair).firstEdge
  sourceSecondIso : MoleculeDataIso
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1).data
    ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data
  sourceSecond_particleSet_eq :
    ((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1).particleSet
  sourceSecond_label_eq : ∀ line,
    (((family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1).lineLabelEquiv
      (sourceSecondIso.incidenceIso.lineEquiv line)).1 =
      definition57ExactEquation510InducedAmbientPermutation relabeling
        (family source).ambient (family target).ambient
        ((((family source).clusters.molecule
          ((family source).joinedPair pair).second.1).lineLabelEquiv line)).1
  sourceSecondEdge_eq :
    ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      sourceSecondIso.incidenceIso.edgeEquiv
        ((family source).joinedPair pair).secondEdge

set_option maxHeartbeats 1000000 in
/-- Transport a pulled-back source joined-pair interaction event to the target
when the target chose the swapped presentation.  The isomorphism-transported
context initially has target second/first slot order and is reversed only by
the proved Definition-5.3 swap theorem. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDockingMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDocking
      family relabeling pair)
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
  let sigma := definition57ExactEquation510InducedAmbientPermutation
    relabeling (family source).ambient (family target).ambient
  let relabeledContext := definition57FixedInteractionContext_relabelInv
    hcovariant sigma
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1)
    z0 wit.context
  let crossedContext := definition57FixedInteractionContext_isoMap
    (first := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1))
    (first' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    docking.sourceFirstIso docking.sourceFirst_particleSet_eq
    docking.sourceFirst_label_eq docking.sourceSecondIso
    docking.sourceSecond_particleSet_eq docking.sourceSecond_label_eq
    z0 relabeledContext
  refine ⟨⟨definition57FixedInteractionContext_swap crossedContext, ?_⟩⟩
  apply (definition53EdgeInteraction_swap_iff hequivariant crossedContext
    ((family target).joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).secondEdge
    ((family target).joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)).firstEdge).mpr
  rw [docking.sourceFirstEdge_eq, docking.sourceSecondEdge_eq]
  exact (definition53EdgeInteraction_isoMap_iff
    (first := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1))
    (second := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1))
    (first' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second' := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    docking.sourceFirstIso docking.sourceFirst_particleSet_eq
    docking.sourceFirst_label_eq docking.sourceSecondIso
    docking.sourceSecond_particleSet_eq docking.sourceSecond_label_eq
    z0 relabeledContext hequivariant
    ((family source).joinedPair pair).firstEdge
    ((family source).joinedPair pair).secondEdge).mpr
    ((definition53EdgeInteraction_relabelInv_iff hequivariant hcovariant
      sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1)
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1)
      z0 wit.context
      ((family source).joinedPair pair).firstEdge
      ((family source).joinedPair pair).secondEdge).mpr
      wit.interaction)

set_option maxHeartbeats 1000000 in
/-- Transport a target joined-pair interaction event back to the pulled source
when the target chose the swapped presentation.  The target witness is first
reversed, then transported through the inverse molecule isomorphisms and the
forward ambient relabeling. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDockingMapInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDocking
      family relabeling pair)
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
  let sigma := definition57ExactEquation510InducedAmbientPermutation
    relabeling (family source).ambient (family target).ambient
  have hlabelFirst : ∀ line : ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule sigma
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1)).lineLabelEquiv
        (docking.sourceFirstIso.symm.incidenceIso.lineEquiv line)).1 =
      (((family target).clusters.molecule
        ((family target).joinedPair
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
  have hlabelSecond : ∀ line : ((family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1).data.incidence.Line,
      ((definition53RelabelOneLayerCMolecule sigma
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1)).lineLabelEquiv
        (docking.sourceSecondIso.symm.incidenceIso.lineEquiv line)).1 =
      (((family target).clusters.molecule
        ((family target).joinedPair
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
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge =
      ((family source).joinedPair pair).firstEdge := by
    rw [docking.sourceFirstEdge_eq]
    exact docking.sourceFirstIso.incidenceIso.edgeEquiv.symm_apply_apply _
  have hedgeSecond : docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge =
      ((family source).joinedPair pair).secondEdge := by
    rw [docking.sourceSecondEdge_eq]
    exact docking.sourceSecondIso.incidenceIso.edgeEquiv.symm_apply_apply _
  let swappedTargetContext :=
    definition57FixedInteractionContext_swap wit.context
  have swappedTargetInteraction : Definition53EdgeInteraction
      swappedTargetContext.toDefinition53InteractionContext
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge :=
    (definition53EdgeInteraction_swap_iff hequivariant wit.context
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge).mpr
      wit.interaction
  let pulledContext := definition57FixedInteractionContext_isoMap
    (first := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).second.1)
    (second := (family target).clusters.molecule
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).first.1)
    (first' := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).first.1))
    (second' := definition53RelabelOneLayerCMolecule sigma
      ((family source).clusters.molecule
        ((family source).joinedPair pair).second.1))
    docking.sourceFirstIso.symm
    docking.sourceFirst_particleSet_eq.symm hlabelFirst
    docking.sourceSecondIso.symm
    docking.sourceSecond_particleSet_eq.symm hlabelSecond
    z0 swappedTargetContext
  have pulledInteraction : Definition53EdgeInteraction
      pulledContext.toDefinition53InteractionContext
      (docking.sourceFirstIso.symm.incidenceIso.edgeEquiv
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).secondEdge)
      (docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).firstEdge) :=
    (definition53EdgeInteraction_isoMap_iff
      (first := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second.1)
      (second := (family target).clusters.molecule
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first.1)
      (first' := definition53RelabelOneLayerCMolecule sigma
        ((family source).clusters.molecule
          ((family source).joinedPair pair).first.1))
      (second' := definition53RelabelOneLayerCMolecule sigma
        ((family source).clusters.molecule
          ((family source).joinedPair pair).second.1))
      docking.sourceFirstIso.symm
      docking.sourceFirst_particleSet_eq.symm hlabelFirst
      docking.sourceSecondIso.symm
      docking.sourceSecond_particleSet_eq.symm hlabelSecond
      z0 swappedTargetContext hequivariant
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge).mpr
      swappedTargetInteraction
  refine ⟨⟨definition57FixedInteractionContext_relabel hcovariant sigma
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1)
    z0 pulledContext, ?_⟩⟩
  rw [← hedgeFirst, ← hedgeSecond]
  exact (definition53EdgeInteraction_relabel_iff hequivariant hcovariant
    sigma
    ((family source).clusters.molecule
      ((family source).joinedPair pair).first.1)
    ((family source).clusters.molecule
      ((family source).joinedPair pair).second.1)
    z0 pulledContext
    (docking.sourceFirstIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).secondEdge)
    (docking.sourceSecondIso.symm.incidenceIso.edgeEquiv
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).firstEdge)).mpr
    pulledInteraction

set_option maxHeartbeats 1000000 in
/-- In the swapped presentation branch, the target joined-pair interaction
event is equivalent to the source event at the ambient-permutation pullback.
Both directions are derived from the swapped docking data; no presentation
alignment premise is consumed. -/
theorem definition57ExactJoinedPairInteractionEvent_swappedDocking_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {pair : Definition57ExactJoinedClusterEdgePair source}
    (docking : Definition57ExactEquation510SwappedJoinedPairDocking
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
            (family source).ambient (family target).ambient) z0) pair :=
  ⟨definition57ExactJoinedPairInteractionEvent_swappedDockingMapInv
      docking hequivariant hcovariant z0,
    definition57ExactJoinedPairInteractionEvent_swappedDockingMap
      docking hequivariant hcovariant z0⟩

end

end Boltzmann.HardSphere
