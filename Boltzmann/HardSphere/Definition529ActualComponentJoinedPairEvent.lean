module

public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairPresentation
public import Boltzmann.HardSphere.SameLabelPairInteractionExistence
public import Boltzmann.HardSphere.Definition529ActualComponentEndpointPresentation

/-!
# Actual component joined-pair interaction events

Both boundaries may independently choose ordered presentations and actual
reconstructed raw edges for the same multiplicity-free unordered index.
The full owned-edge dichotomy, not an owner-only equality, identifies the
actual reconstructed edges. Genuine interaction contexts are then built in
both directions by the same-physical-label isomorphisms or slot reversal.

The resulting event and scalar-factor equalities use the SAME supplied
truncated dynamics and original initial configuration. There is no added
context-existence, edge-alignment, rule-equivariance or local-flow premise.
This does not yet reindex the whole pair product or identify the certified
overlap-order factor with the paper's pair-composed-time order event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The existing joined-pair witness is exactly existence of its complete
fixed interaction context with the literal presented-edge interaction. -/
theorem definition57ExactJoinedPairInteractionEvent_iff_exists_context
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition57ExactJoinedPairInteractionEvent truncated M boundary z0 pair ↔
      ∃ context : Definition57FixedInteractionContext truncated
        (boundary.clusters.molecule (boundary.joinedPair pair).first.1)
        (boundary.clusters.molecule (boundary.joinedPair pair).second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          (boundary.joinedPair pair).firstEdge
          (boundary.joinedPair pair).secondEdge := by
  constructor
  · rintro ⟨witness⟩
    exact ⟨witness.context, witness.interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨{ context := context, interaction := interaction }⟩

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))

private theorem actualEndpointPair_exists_interaction_iff
    (localFirst localSecond : Definition57ExactClusterEdge
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part))
    (originalFirst originalSecond : Definition57ExactClusterEdge realization.retained)
    (hfirst : originalFirst = definition57ExactClusterEdgeEmbeddingSelectedSource
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localFirst)
    (hsecond : originalSecond = definition57ExactClusterEdgeEmbeddingSelectedSource
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localSecond)
    (localFirstEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule localFirst.1).data.incidence.Edge)
    (localSecondEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule localSecond.1).data.incidence.Edge)
    (originalFirstEdge : (realization.equation510Boundary.clusters.molecule
      originalFirst.1).data.incidence.Edge)
    (originalSecondEdge : (realization.equation510Boundary.clusters.molecule
      originalSecond.1).data.incidence.Edge)
    (hlocalFirst : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.realizes localFirst.1).deletedEdgeEquiv
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.molecule localFirst.1).data.incidence.maximalOvSegmentOf
            localFirstEdge) = localFirst.2)
    (hlocalSecond : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.realizes localSecond.1).deletedEdgeEquiv
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.molecule localSecond.1).data.incidence.maximalOvSegmentOf
            localSecondEdge) = localSecond.2)
    (horiginalFirst : (realization.equation510Boundary.clusters.realizes
      originalFirst.1).deletedEdgeEquiv
        ((realization.equation510Boundary.clusters.molecule
          originalFirst.1).data.incidence.maximalOvSegmentOf originalFirstEdge) = originalFirst.2)
    (horiginalSecond : (realization.equation510Boundary.clusters.realizes
      originalSecond.1).deletedEdgeEquiv
        ((realization.equation510Boundary.clusters.molecule
          originalSecond.1).data.incidence.maximalOvSegmentOf originalSecondEdge) = originalSecond.2)
    (z0 : Definition51FullConfiguration d N) :
    (∃ context : Definition57FixedInteractionContext realization.truncated
      (realization.equation510Boundary.clusters.molecule originalFirst.1)
      (realization.equation510Boundary.clusters.molecule originalSecond.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        originalFirstEdge originalSecondEdge) ↔
    (∃ context : Definition57FixedInteractionContext realization.truncated
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localFirst.1)
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localSecond.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        localFirstEdge localSecondEdge) := by
  subst originalFirst
  subst originalSecond
  have hrawFirst := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localFirst _ rfl localFirstEdge originalFirstEdge hlocalFirst horiginalFirst)
  have hrawSecond := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localSecond _ rfl localSecondEdge originalSecondEdge hlocalSecond horiginalSecond)
  rw [hrawFirst, hrawSecond]
  exact definition53_exists_edgeInteraction_isoMap_iff_sameLabels
    (realization.retainedActualComponentReconstructionDataIso Hprev part localFirst.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localFirst.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localFirst.1 line).symm)
    (realization.retainedActualComponentReconstructionDataIso Hprev part localSecond.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localSecond.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localSecond.1 line).symm)
    z0 localFirstEdge localSecondEdge

/-- Each actual local multiplicity-free joined pair has exactly the
original interaction event, for independently chosen boundary presentations
and the unchanged dynamics and initial configuration. -/
theorem retainedActualComponentJoinedPair_interactionEvent_iff
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    Definition57ExactJoinedPairInteractionEvent realization.truncated realization.retained
      realization.equation510Boundary z0
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        pair) ↔
    Definition57ExactJoinedPairInteractionEvent realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair := by
  let localPresentation :=
    (realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair
  let originalPresentation := realization.equation510Boundary.joinedPair
    (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) pair)
  refine (definition57ExactJoinedPairInteractionEvent_iff_exists_context
    realization.truncated realization.retained realization.equation510Boundary z0 _).trans ?_
  refine Iff.trans ?_ (definition57ExactJoinedPairInteractionEvent_iff_exists_context
    realization.truncated
    (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair).symm
  obtain ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩ :=
    definition57ExactJoinedPairPresentation_selectedSource_aligned_or_swapped
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      realization.equation510Boundary
      (realization.retainedActualComponentCarrierBoundary Hprev part) pair
  · exact actualEndpointPair_exists_interaction_iff realization Hprev part
      localPresentation.first localPresentation.second
      originalPresentation.first originalPresentation.second hfirst hsecond
      localPresentation.firstEdge localPresentation.secondEdge
      originalPresentation.firstEdge originalPresentation.secondEdge
      localPresentation.firstEdge_eq localPresentation.secondEdge_eq
      originalPresentation.firstEdge_eq originalPresentation.secondEdge_eq z0
  · exact (actualEndpointPair_exists_interaction_iff realization Hprev part
      localPresentation.second localPresentation.first
      originalPresentation.first originalPresentation.second hfirst hsecond
      localPresentation.secondEdge localPresentation.firstEdge
      originalPresentation.firstEdge originalPresentation.secondEdge
      localPresentation.secondEdge_eq localPresentation.firstEdge_eq
      originalPresentation.firstEdge_eq originalPresentation.secondEdge_eq z0).trans
        (definition53_exists_edgeInteraction_swap_iff_sameLabels
          z0 localPresentation.firstEdge localPresentation.secondEdge)

/-- Pointwise equality of the actual local and original interaction
factors follows from their event equivalence, before any product reindexing. -/
theorem retainedActualComponentJoinedPair_interactionIndicator_eq
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    definition57ExactJoinedPairInteractionIndicator realization.truncated realization.retained
      realization.equation510Boundary z0
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        pair) =
    definition57ExactJoinedPairInteractionIndicator realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair :=
  congrArg definition57PropositionIndicator
    (propext (realization.retainedActualComponentJoinedPair_interactionEvent_iff
      Hprev part z0 pair))

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
