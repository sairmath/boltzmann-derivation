module

public import Boltzmann.HardSphere.SameLabelPairTimedInteractionExistence
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairPresentation
public import Boltzmann.HardSphere.Definition529ActualComponentEndpointPresentation

/-!
# Actual component joined-pair interactions at a supplied pre-collision time

The existing joined-pair interaction witness carries a genuine fixed
interaction context. Its pre-collision predicate at ONE supplied time is
preserved through actual component reconstruction, including independently
chosen raw-edge presentations and either endpoint ordering.

Both directions construct the required context through the same-label full
isomorphisms or slot reversal. The full owned-edge equality proves actual
raw-edge alignment before either predicate is transported. The truncated
dynamics, original initial configuration and supplied time are unchanged.

No first-time selection, overlap-time uniqueness, order-choice independence,
certified order factor or new dynamics identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- A timed instance of the EXISTING joined-pair interaction witness is
exactly a genuine context with both interaction and pre-collision at the
same specified time. No context-existence premise is added. -/
theorem definition57ExactJoinedPairInteractionPrecollision_iff_exists_context
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0) :
    (∃ witness : Definition57ExactJoinedPairInteractionWitness
      truncated M boundary z0 pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (boundary.joinedPair pair).firstEdge
        (boundary.joinedPair pair).secondEdge time) ↔
    (∃ context : Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule (boundary.joinedPair pair).first.1)
      (boundary.clusters.molecule (boundary.joinedPair pair).second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
          (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge ∧
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge time) := by
  constructor
  · rintro ⟨witness, htime⟩
    exact ⟨witness.context, witness.interaction, htime⟩
  · rintro ⟨context, interaction, htime⟩
    exact ⟨{ context := context, interaction := interaction }, htime⟩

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

private theorem actualEndpointPair_exists_timedInteraction_iff
    (localFirst localSecond : Definition57ExactClusterEdge
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part))
    (originalFirst originalSecond : Definition57ExactClusterEdge realization.retained)
    (hfirst : originalFirst = definition57ExactClusterEdgeEmbeddingSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localFirst)
    (hsecond : originalSecond = definition57ExactClusterEdgeEmbeddingSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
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
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0) :
    (∃ context : Definition57FixedInteractionContext realization.truncated
      (realization.equation510Boundary.clusters.molecule originalFirst.1)
      (realization.equation510Boundary.clusters.molecule originalSecond.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
          originalFirstEdge originalSecondEdge ∧
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          originalFirstEdge originalSecondEdge time) ↔
    (∃ context : Definition57FixedInteractionContext realization.truncated
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localFirst.1)
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localSecond.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
          localFirstEdge localSecondEdge ∧
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          localFirstEdge localSecondEdge time) := by
  subst originalFirst
  subst originalSecond
  have hrawFirst := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localFirst _ rfl localFirstEdge originalFirstEdge hlocalFirst horiginalFirst)
  have hrawSecond := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localSecond _ rfl localSecondEdge originalSecondEdge hlocalSecond horiginalSecond)
  rw [hrawFirst, hrawSecond]
  exact definition53_exists_timedEdgeInteraction_isoMap_iff_sameLabels
    (realization.retainedActualComponentReconstructionDataIso Hprev part localFirst.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localFirst.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localFirst.1 line).symm)
    (realization.retainedActualComponentReconstructionDataIso Hprev part localSecond.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localSecond.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localSecond.1 line).symm)
    z0 localFirstEdge localSecondEdge time

/-- An actual component joined pair admits a genuine interaction witness
with pre-collision at the specified time exactly when its ORIGINAL embedded
pair does. Both presentations, all physical coordinates and the time remain
literal; neither time selection nor uniqueness is required. -/
theorem retainedActualComponentJoinedPair_interactionPrecollision_iff
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) (time : ℝ≥0) :
    let originalPair := definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) pair
    (∃ witness : Definition57ExactJoinedPairInteractionWitness realization.truncated
      realization.retained realization.equation510Boundary z0 originalPair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (realization.equation510Boundary.joinedPair originalPair).firstEdge
        (realization.equation510Boundary.joinedPair originalPair).secondEdge time) ↔
    (∃ witness : Definition57ExactJoinedPairInteractionWitness realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        ((realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair).firstEdge
        ((realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair).secondEdge
        time) := by
  let localPresentation :=
    (realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair
  let originalPresentation := realization.equation510Boundary.joinedPair
    (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) pair)
  refine (definition57ExactJoinedPairInteractionPrecollision_iff_exists_context
    realization.truncated realization.retained realization.equation510Boundary z0 _ time).trans ?_
  refine Iff.trans ?_ (definition57ExactJoinedPairInteractionPrecollision_iff_exists_context
    realization.truncated
    (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair time).symm
  obtain ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩ :=
    definition57ExactJoinedPairPresentation_selectedSource_aligned_or_swapped
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      realization.equation510Boundary
      (realization.retainedActualComponentCarrierBoundary Hprev part) pair
  · exact actualEndpointPair_exists_timedInteraction_iff realization Hprev part
      localPresentation.first localPresentation.second
      originalPresentation.first originalPresentation.second hfirst hsecond
      localPresentation.firstEdge localPresentation.secondEdge
      originalPresentation.firstEdge originalPresentation.secondEdge
      localPresentation.firstEdge_eq localPresentation.secondEdge_eq
      originalPresentation.firstEdge_eq originalPresentation.secondEdge_eq z0 time
  · exact (actualEndpointPair_exists_timedInteraction_iff realization Hprev part
      localPresentation.second localPresentation.first
      originalPresentation.first originalPresentation.second hfirst hsecond
      localPresentation.secondEdge localPresentation.firstEdge
      originalPresentation.firstEdge originalPresentation.secondEdge
      localPresentation.secondEdge_eq localPresentation.firstEdge_eq
      originalPresentation.firstEdge_eq originalPresentation.secondEdge_eq z0 time).trans
        (definition53_exists_timedEdgeInteraction_swap_iff_sameLabels
          z0 localPresentation.firstEdge localPresentation.secondEdge time)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
