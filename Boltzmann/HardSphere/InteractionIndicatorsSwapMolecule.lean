module

public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Swap symmetry of Definition-5.3 edge interaction

Definition 5.3 presents two disjoint one-layer C-molecules in ordered first
and second slots, although its collision pair and the joined-pair factor in
equation (5.10) are intrinsically unordered.  This file proves that reversing
the two molecule slots and the two selected edges preserves the complete edge
interaction event.

The proof keeps every dependent carrier explicit.  Reversing the two-block
family leaves the ambient composed partial flow unchanged.  The two union
coordinate systems are related by the identity on physical labels, under
which the selected edge-particle pair is carried to the same unordered pair.
The fixed interaction context is then reversed by exchanging its two
topological-reduction witnesses and transporting admissibility along the
resulting trajectory conjugation.

The governing-value step uses `Definition51RuleRelabelEquivariance`: the two
finite union coordinate carriers are equivalent presentations of the same
physical label set, and the rule must read only that physical history and its
unordered particle pair.  No Penrose carrier boundary or docking premise is
used here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Reverse the two ordered slots of a disjoint molecule pair. -/
def definition53SwapDisjointMoleculePair
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition53DisjointMoleculePair N ell where
  first := molecules.second
  second := molecules.first
  particleSets_disjoint := molecules.particleSets_disjoint.symm

/-- The first molecule of the reversed pair is the original second
molecule. -/
@[simp]
theorem definition53SwapDisjointMoleculePair_first
    (molecules : Definition53DisjointMoleculePair N ell) :
    (definition53SwapDisjointMoleculePair molecules).first =
      molecules.second :=
  rfl

/-- The second molecule of the reversed pair is the original first
molecule. -/
@[simp]
theorem definition53SwapDisjointMoleculePair_second
    (molecules : Definition53DisjointMoleculePair N ell) :
    (definition53SwapDisjointMoleculePair molecules).second =
      molecules.first :=
  rfl

/-- Reversing the two molecule slots leaves their union particle set
unchanged. -/
@[simp]
theorem definition53SwapDisjointMoleculePair_unionParticleSet
    (molecules : Definition53DisjointMoleculePair N ell) :
    (definition53SwapDisjointMoleculePair molecules).unionParticleSet =
      molecules.unionParticleSet := by
  simp only [Definition53DisjointMoleculePair.unionParticleSet,
    definition53SwapDisjointMoleculePair_first,
    definition53SwapDisjointMoleculePair_second]
  exact Finset.union_comm _ _

/-- The identity on physical labels between the union carriers before and
after reversing the two molecule slots. -/
def definition53SwapUnionCastEquiv
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition51SubsetLabel molecules.unionParticleSet ≃
      Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair molecules).unionParticleSet :=
  Equiv.subtypeEquivRight (fun label => by
    simp only [Definition53DisjointMoleculePair.unionParticleSet,
      definition53SwapDisjointMoleculePair_first,
      definition53SwapDisjointMoleculePair_second, Finset.mem_union]
    exact or_comm)

/-- The union-carrier equivalence induced by slot reversal preserves the
underlying physical label. -/
@[simp]
theorem definition53SwapUnionCastEquiv_coe
    (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.unionParticleSet) :
    (definition53SwapUnionCastEquiv molecules label).1 = label.1 :=
  rfl

/-- The finite-coordinate equivalence induced by the identity-on-labels
union-carrier equivalence. -/
noncomputable def definition53SwapUnionIndexEquiv
    (molecules : Definition53DisjointMoleculePair N ell) :
    Fin (Fintype.card
        (Definition51SubsetLabel molecules.unionParticleSet)) ≃
      Fin (Fintype.card (Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair
          molecules).unionParticleSet)) :=
  (Fintype.equivFin _).symm.trans
    ((definition53SwapUnionCastEquiv molecules).trans (Fintype.equivFin _))

/-- Reversing the two blocks of a disjoint molecule pair leaves the ambient
composed partial flow unchanged. -/
theorem definition51AmbientComposedPartialFlowMap_swap_disjointPair
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (time : ℝ≥0) (z0 : Definition51FullConfiguration d N) :
    definition51AmbientComposedPartialFlowMap family
        (definition53SwapDisjointMoleculePair
          molecules).composedSubsets time z0 =
      definition51AmbientComposedPartialFlowMap family
        molecules.composedSubsets time z0 := by
  funext label
  classical
  by_cases hfirst : label ∈ molecules.first.particleSet
  · rw [definition51AmbientComposedPartialFlowMap_apply_mem family
      molecules.composedSubsets time z0 0 label (by simpa)]
    rw [definition51AmbientComposedPartialFlowMap_apply_mem family
      (definition53SwapDisjointMoleculePair molecules).composedSubsets
      time z0 1 label (by simpa)]
    rfl
  · by_cases hsecond : label ∈ molecules.second.particleSet
    · rw [definition51AmbientComposedPartialFlowMap_apply_mem family
        molecules.composedSubsets time z0 1 label (by simpa)]
      rw [definition51AmbientComposedPartialFlowMap_apply_mem family
        (definition53SwapDisjointMoleculePair molecules).composedSubsets
        time z0 0 label (by simpa)]
      rfl
    · rw [definition51AmbientComposedPartialFlowMap_apply_not_mem family
        molecules.composedSubsets time z0 label (by
          intro index
          fin_cases index <;> simpa)]
      rw [definition51AmbientComposedPartialFlowMap_apply_not_mem family
        (definition53SwapDisjointMoleculePair molecules).composedSubsets
        time z0 label (by
          intro index
          fin_cases index <;> simpa)]

/-- The composed union trajectories before and after slot reversal are
conjugate by the identity-on-labels union-coordinate equivalence. -/
theorem definition53ComposedUnionTrajectory_swap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition53ComposedUnionTrajectory truncated molecules z0)
      (definition53ComposedUnionTrajectory truncated
        (definition53SwapDisjointMoleculePair molecules) z0)
      (definition53SwapUnionIndexEquiv molecules) := by
  intro time index
  have hindex : (Fintype.equivFin (Definition51SubsetLabel
      (definition53SwapDisjointMoleculePair
        molecules).unionParticleSet)).symm
      (definition53SwapUnionIndexEquiv molecules index) =
      definition53SwapUnionCastEquiv molecules
        ((Fintype.equivFin (Definition51SubsetLabel
          molecules.unionParticleSet)).symm index) := by
    show (Fintype.equivFin (Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair
          molecules).unionParticleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair molecules).unionParticleSet))
        (definition53SwapUnionCastEquiv molecules
          ((Fintype.equivFin (Definition51SubsetLabel
            molecules.unionParticleSet)).symm index))) = _
    rw [Equiv.symm_apply_apply]
  show definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets time z0
      ((Fintype.equivFin (Definition51SubsetLabel
        molecules.unionParticleSet)).symm index).1 =
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      (definition53SwapDisjointMoleculePair molecules).composedSubsets
      time z0
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53SwapDisjointMoleculePair
          molecules).unionParticleSet)).symm
        (definition53SwapUnionIndexEquiv molecules index)).1
  rw [hindex, definition53SwapUnionCastEquiv_coe]
  exact congrFun
    (definition51AmbientComposedPartialFlowMap_swap_disjointPair
      truncated.partialDynamics molecules time z0).symm _

/-- The union-coordinate equivalence sends a first-molecule edge particle
to the same edge particle in the reversed pair's second slot. -/
theorem definition53SwapUnionIndexEquiv_firstEdgeParticle
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.first.data.incidence.Edge) :
    definition53SwapUnionIndexEquiv molecules
        (molecules.firstEdgeParticle edge) =
      (definition53SwapDisjointMoleculePair
        molecules).secondEdgeParticle edge := by
  show (Fintype.equivFin _)
      (definition53SwapUnionCastEquiv molecules
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.firstLabelInUnion
            (molecules.first.lineLabelEquiv
              (molecules.first.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  refine congrArg (Fintype.equivFin _) (Subtype.ext ?_)
  rfl

/-- The union-coordinate equivalence sends a second-molecule edge particle
to the same edge particle in the reversed pair's first slot. -/
theorem definition53SwapUnionIndexEquiv_secondEdgeParticle
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.second.data.incidence.Edge) :
    definition53SwapUnionIndexEquiv molecules
        (molecules.secondEdgeParticle edge) =
      (definition53SwapDisjointMoleculePair
        molecules).firstEdgeParticle edge := by
  show (Fintype.equivFin _)
      (definition53SwapUnionCastEquiv molecules
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.secondLabelInUnion
            (molecules.second.lineLabelEquiv
              (molecules.second.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  refine congrArg (Fintype.equivFin _) (Subtype.ext ?_)
  rfl

/-- Reversing both molecule slots and selected edges preserves their
unordered physical particle pair under the union-coordinate equivalence. -/
theorem definition53SwapUnionIndexEquiv_edgeParticlePair
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    distinctLabelPairCongr (definition53SwapUnionIndexEquiv molecules)
        (molecules.edgeParticlePair firstEdge secondEdge) =
      (definition53SwapDisjointMoleculePair molecules).edgeParticlePair
        secondEdge firstEdge := by
  apply Subtype.ext
  rw [distinctLabelPairCongr_coe]
  show Sym2.map _
      (Sym2.mk (molecules.firstEdgeParticle firstEdge)
        (molecules.secondEdgeParticle secondEdge)) =
    Sym2.mk
      ((definition53SwapDisjointMoleculePair molecules).firstEdgeParticle
        secondEdge)
      ((definition53SwapDisjointMoleculePair molecules).secondEdgeParticle
        firstEdge)
  rw [Sym2.map_mk,
    definition53SwapUnionIndexEquiv_firstEdgeParticle,
    definition53SwapUnionIndexEquiv_secondEdgeParticle]
  exact Sym2.eq_swap

/-- Reverse a fixed interaction context by exchanging the molecule slots and
their reduction witnesses.  Admissibility is transported along the composed
union trajectory conjugation. -/
noncomputable def definition57FixedInteractionContext_swap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0) :
    Definition57FixedInteractionContext truncated second first z0 :=
  { particleSets_disjoint := context.particleSets_disjoint.symm
    firstReduction := context.secondReduction
    secondReduction := context.firstReduction
    composedAdmissible :=
      (definition53ComposedUnionTrajectory_swap
        (definition57DisjointMoleculePair first second
          context.particleSets_disjoint) z0).admissibleTrajectory_map
        context.composedAdmissible }

/-- The first selected piece in the reversed context has the time carrier of
the original second selected piece. -/
@[simp]
theorem definition57FixedInteractionContext_swap_firstEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (edge : second.data.incidence.Edge) :
    ((definition57FixedInteractionContext_swap
      context).toDefinition53InteractionContext.firstEdgePiece edge).times =
      (context.toDefinition53InteractionContext.secondEdgePiece edge).times :=
  rfl

/-- The second selected piece in the reversed context has the time carrier of
the original first selected piece. -/
@[simp]
theorem definition57FixedInteractionContext_swap_secondEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (edge : first.data.incidence.Edge) :
    ((definition57FixedInteractionContext_swap
      context).toDefinition53InteractionContext.secondEdgePiece edge).times =
      (context.toDefinition53InteractionContext.firstEdgePiece edge).times :=
  rfl

/-- Edge pre-collision is invariant when the two molecule slots and selected
edges are reversed. -/
theorem definition53EdgePrecollisionAt_swap_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0) :
    Definition53EdgePrecollisionAt
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge time ↔
      Definition53EdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge time := by
  have hprecoll := (definition53ComposedUnionTrajectory_swap
    (truncated := truncated)
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint) z0).particlePairPrecollisionalAt_iff
      epsilon time
      ((definition57DisjointMoleculePair first second
        context.particleSets_disjoint).edgeParticlePair firstEdge secondEdge)
  rw [definition53SwapUnionIndexEquiv_edgeParticlePair] at hprecoll
  unfold Definition53EdgePrecollisionAt
  rw [definition57FixedInteractionContext_swap_firstEdgePiece_times,
    definition57FixedInteractionContext_swap_secondEdgePiece_times]
  constructor
  · rintro ⟨htime, hsecond, hfirst, hpair⟩
    exact ⟨htime, hfirst, hsecond, hprecoll.mpr hpair⟩
  · rintro ⟨htime, hfirst, hsecond, hpair⟩
    exact ⟨htime, hsecond, hfirst, hprecoll.mp hpair⟩

/-- The no-overlap branch of Definition 5.3(3) is invariant under reversing
the two molecule slots and selected edges. -/
theorem definition53NoOverlap_swap_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53NoOverlap
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53NoOverlap context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  forall_congr' fun time => not_congr
    (definition53EdgePrecollisionAt_swap_iff context firstEdge secondEdge
      time)

/-- Under rule relabel equivariance, the Definition-4.3 governing Boolean is
unchanged after reversing the two molecule slots and selected edges. -/
theorem definition53ComposedGoverningValue_swap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time := by
  let molecules := definition57DisjointMoleculePair first second
    context.particleSets_disjoint
  let swapped := definition57DisjointMoleculePair second first
    context.particleSets_disjoint.symm
  have hconjTraj := definition53ComposedUnionTrajectory_swap
    (truncated := truncated) molecules z0
  have hrule := hequivariant
    molecules.unionParticleSet swapped.unionParticleSet
    (definition53SwapUnionCastEquiv molecules) time
    (context.toDefinition53InteractionContext.composedHistory time)
    ((definition57FixedInteractionContext_swap
      context).toDefinition53InteractionContext.composedHistory time)
    (fun s index => (hconjTraj s.1 index).symm)
    (molecules.edgeParticlePair firstEdge secondEdge)
  change rule swapped.unionParticleSet time
      ((definition57FixedInteractionContext_swap
        context).toDefinition53InteractionContext.composedHistory time)
      (distinctLabelPairCongr (definition53SwapUnionIndexEquiv molecules)
        (molecules.edgeParticlePair firstEdge secondEdge)) =
    rule molecules.unionParticleSet time
      (context.toDefinition53InteractionContext.composedHistory time)
      (molecules.edgeParticlePair firstEdge secondEdge) at hrule
  rw [show distinctLabelPairCongr
      (definition53SwapUnionIndexEquiv molecules)
      (molecules.edgeParticlePair firstEdge secondEdge) =
      swapped.edgeParticlePair secondEdge firstEdge from
    definition53SwapUnionIndexEquiv_edgeParticlePair molecules firstEdge
      secondEdge] at hrule
  rw [definition53ComposedGoverningValue_eq_rule,
    definition53ComposedGoverningValue_eq_rule]
  exact hrule

/-- The truncated-overlap branch of Definition 5.3(3) is invariant under
reversing the two molecule slots and selected edges. -/
theorem definition53TruncatedOverlap_swap_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53TruncatedOverlap context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_swap_iff context firstEdge secondEdge
      time)
    (by rw [definition53ComposedGoverningValue_swap hequivariant context
      firstEdge secondEdge time])

/-- Definition 5.3(3)'s noninteraction predicate is invariant under reversing
the two molecule slots and selected edges. -/
theorem definition53EdgeNoninteraction_swap_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53EdgeNoninteraction context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  or_congr
    (definition53NoOverlap_swap_iff context firstEdge secondEdge)
    (definition53TruncatedOverlap_swap_iff hequivariant context firstEdge
      secondEdge)

/-- Remark 5.4's edge-interaction relation is invariant under reversing the
two molecule slots and selected edges. -/
theorem definition53EdgeInteraction_swap_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_swap
          context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  not_congr (definition53EdgeNoninteraction_swap_iff hequivariant context
    firstEdge secondEdge)

end

end Boltzmann.HardSphere
