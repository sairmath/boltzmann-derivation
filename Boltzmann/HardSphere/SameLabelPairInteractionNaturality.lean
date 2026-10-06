module

public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Pair interaction under isomorphisms preserving the same physical labels

Unlike an ambient relabeling, an identity-on-physical-label molecule
isomorphism does not change the union particle subset. The canonical union
coordinate change is therefore just equality transport, and the composed
history and physical pair are literally the same arguments of the SAME
selected governing rule. No rule-equivariance, oracle-naturality, or partial
dynamics covariance hypothesis is required for this case.

The edge statements concern the actual image edges of the supplied full
molecule-data isomorphisms. They do not identify those images with separate
boundary presentations, and do not infer raw-edge identity from line identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- An arbitrary unchanged physical subset rule takes equal values when
the subset labels, full history and particle pair are equality transports. -/
theorem definition51ModifiedEvolutionRule_value_eq_of_identitySubsetLabels
    (lambda lambda' : Definition51ParticleSubset N) (hset : lambda' = lambda)
    (labels : Definition51SubsetLabel lambda ≃ Definition51SubsetLabel lambda')
    (hlabels : ∀ label, (labels label).1 = label.1)
    (elapsed : ℝ≥0)
    (history : AdmissibleHistory d
      (Fintype.card (Definition51SubsetLabel lambda)) epsilon elapsed)
    (history' : AdmissibleHistory d
      (Fintype.card (Definition51SubsetLabel lambda')) epsilon elapsed)
    (hhistory : ∀ (s : HistoryTime elapsed)
      (index : Fin (Fintype.card (Definition51SubsetLabel lambda))),
      history'.1 s ((Fintype.equivFin _)
        (labels ((Fintype.equivFin _).symm index))) = history.1 s index)
    (pair : DistinctParticlePair
      (Fintype.card (Definition51SubsetLabel lambda))) :
    rule lambda' elapsed history'
        (distinctLabelPairCongr
          ((Fintype.equivFin _).symm.trans (labels.trans (Fintype.equivFin _))) pair) =
      rule lambda elapsed history pair := by
  subst lambda'
  have hlabelsEq : labels = Equiv.refl _ := by
    apply Equiv.ext
    intro label
    exact Subtype.ext (hlabels label)
  subst labels
  have hhistoryEq : history' = history := by
    apply Subtype.ext
    funext s index
    simpa only [Equiv.refl_apply, Equiv.apply_symm_apply] using hhistory s index
  have hindex :
      (Fintype.equivFin (Definition51SubsetLabel lambda)).symm.trans
          ((Equiv.refl _).trans (Fintype.equivFin _)) = Equiv.refl _ := by
    apply Equiv.ext
    intro index
    exact (Fintype.equivFin (Definition51SubsetLabel lambda)).apply_symm_apply index
  have hpair : distinctLabelPairCongr
      ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm.trans
        ((Equiv.refl _).trans (Fintype.equivFin _))) pair = pair := by
    rw [hindex]
    apply Subtype.ext
    change Sym2.map id pair.1 = pair.1
    exact congrFun Sym2.map_id pair.1
  rw [hhistoryEq, hpair]

section IsoMap

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {first second first' second' : Definition53OneLayerCMolecule N ell}
  (iso₁ : MoleculeDataIso first.data first'.data)
  (hset₁ : first'.particleSet = first.particleSet)
  (hlabel₁ : ∀ line : first.data.incidence.Line,
    (first'.lineLabelEquiv (iso₁.incidenceIso.lineEquiv line)).1 =
      (first.lineLabelEquiv line).1)
  (iso₂ : MoleculeDataIso second.data second'.data)
  (hset₂ : second'.particleSet = second.particleSet)
  (hlabel₂ : ∀ line : second.data.incidence.Line,
    (second'.lineLabelEquiv (iso₂.incidenceIso.lineEquiv line)).1 =
      (second.lineLabelEquiv line).1)
  (z0 : Definition51FullConfiguration d N)
  (context : Definition57FixedInteractionContext truncated first second z0)

/-- On the same physical labels, the transported context reads exactly the
same union-subset rule, history, and pair at every elapsed time. -/
theorem definition53ComposedGoverningValue_isoMap_sameLabels
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time := by
  have hdisjoint' : Disjoint first'.particleSet second'.particleSet := by
    rw [hset₁, hset₂]
    exact context.particleSets_disjoint
  let molecules := definition57DisjointMoleculePair first second context.particleSets_disjoint
  let molecules' := definition57DisjointMoleculePair first' second' hdisjoint'
  have hconj := definition53ComposedUnionTrajectory_congr
    (truncated := truncated) molecules molecules' hset₁ hset₂ z0
  have hrule := definition51ModifiedEvolutionRule_value_eq_of_identitySubsetLabels (rule := rule)
    molecules.unionParticleSet molecules'.unionParticleSet
    (by change first'.particleSet ∪ second'.particleSet =
          first.particleSet ∪ second.particleSet
        rw [hset₁, hset₂])
    (definition53SameParticleSetsUnionCastEquiv molecules molecules' hset₁ hset₂)
    (fun label => rfl) time
    (context.toDefinition53InteractionContext.composedHistory time)
    ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
      iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext.composedHistory time)
    (fun s index => (hconj s.1 index).symm)
    (molecules.edgeParticlePair firstEdge secondEdge)
  change rule molecules'.unionParticleSet time _
      (distinctLabelPairCongr
        (definition53SameParticleSetsUnionIndexEquiv molecules molecules' hset₁ hset₂)
        (molecules.edgeParticlePair firstEdge secondEdge)) = _ at hrule
  rw [definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
    molecules molecules' hset₁ hset₂ iso₁ hlabel₁ iso₂ hlabel₂ firstEdge secondEdge] at hrule
  rw [definition53ComposedGoverningValue_eq_rule, definition53ComposedGoverningValue_eq_rule]
  exact hrule

/-- The exact Definition-5.3 truncated-overlap predicate transports without
any added rule-equivariance premise when physical labels are unchanged. -/
theorem definition53TruncatedOverlap_isoMap_iff_sameLabels
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53TruncatedOverlap
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_isoMap_iff iso₁ hset₁ hlabel₁
      iso₂ hset₂ hlabel₂ z0 context firstEdge secondEdge time)
    (by rw [definition53ComposedGoverningValue_isoMap_sameLabels
      iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context firstEdge secondEdge time])

/-- Complete edge noninteraction is unchanged at the actual isomorphic
image edges, on the SAME physical subset dynamics and initial state. -/
theorem definition53EdgeNoninteraction_isoMap_iff_sameLabels
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeNoninteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  or_congr
    (definition53NoOverlap_isoMap_iff iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂
      z0 context firstEdge secondEdge)
    (definition53TruncatedOverlap_isoMap_iff_sameLabels iso₁ hset₁ hlabel₁
      iso₂ hset₂ hlabel₂ z0 context firstEdge secondEdge)

/-- The complementary interaction relation is likewise invariant under
the genuine same-physical-label full molecule-data isomorphisms. -/
theorem definition53EdgeInteraction_isoMap_iff_sameLabels
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0 context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  not_congr (definition53EdgeNoninteraction_isoMap_iff_sameLabels
    iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context firstEdge secondEdge)

end IsoMap

end

end Boltzmann.HardSphere
