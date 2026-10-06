module

public import Boltzmann.HardSphere.SameLabelPairInteractionExistence

/-!
# Genuine timed pair interaction on unchanged physical labels

Existence of a complete interaction witness together with a selected actual
pre-collision at a GIVEN numeric time transports through the actual same-label
isomorphisms and pair-slot swap. Both predicates use the SAME constructed
context, including its actual edge pieces and composed history.

The time is not reselected, minimized or assumed unique. This is neither
choice independence of paper overlap times nor an identification with a
full-set certified overlap schedule.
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
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}

/-- Actual interaction and its selected edge-piece pre-collision at the
SAME time transport together through genuine full same-label isomorphisms. -/
theorem definition53_exists_timedEdgeInteraction_isoMap_iff_sameLabels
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
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    (∃ context : Definition57FixedInteractionContext truncated first' second' z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ∧
      Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) time) ↔
    (∃ context : Definition57FixedInteractionContext truncated first second z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge ∧
      Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        firstEdge secondEdge time) := by
  have hinverse₁ : ∀ line : first'.data.incidence.Line,
      (first.lineLabelEquiv (iso₁.symm.incidenceIso.lineEquiv line)).1 =
        (first'.lineLabelEquiv line).1 := by
    intro line
    have hread := hlabel₁ (iso₁.incidenceIso.lineEquiv.symm line)
    rw [Equiv.apply_symm_apply] at hread
    exact hread.symm
  have hinverse₂ : ∀ line : second'.data.incidence.Line,
      (second.lineLabelEquiv (iso₂.symm.incidenceIso.lineEquiv line)).1 =
        (second'.lineLabelEquiv line).1 := by
    intro line
    have hread := hlabel₂ (iso₂.incidenceIso.lineEquiv.symm line)
    rw [Equiv.apply_symm_apply] at hread
    exact hread.symm
  constructor
  · rintro ⟨context, interaction, precollision⟩
    refine ⟨definition57FixedInteractionContext_isoMap
      iso₁.symm hset₁.symm hinverse₁ iso₂.symm hset₂.symm hinverse₂ z0 context, ?_⟩
    have hinteraction := (definition53EdgeInteraction_isoMap_iff_sameLabels
      iso₁.symm hset₁.symm hinverse₁ iso₂.symm hset₂.symm hinverse₂ z0 context
      (iso₁.incidenceIso.edgeEquiv firstEdge)
      (iso₂.incidenceIso.edgeEquiv secondEdge)).mpr interaction
    have hprecollision := (definition53EdgePrecollisionAt_isoMap_iff
      iso₁.symm hset₁.symm hinverse₁ iso₂.symm hset₂.symm hinverse₂ z0 context
      (iso₁.incidenceIso.edgeEquiv firstEdge)
      (iso₂.incidenceIso.edgeEquiv secondEdge) time).mpr precollision
    simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm,
      Equiv.symm_apply_apply] using And.intro hinteraction hprecollision
  · rintro ⟨context, interaction, precollision⟩
    exact ⟨definition57FixedInteractionContext_isoMap
      iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context,
      (definition53EdgeInteraction_isoMap_iff_sameLabels
        iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context
        firstEdge secondEdge).mpr interaction,
      (definition53EdgePrecollisionAt_isoMap_iff
        iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context
        firstEdge secondEdge time).mpr precollision⟩

/-- A selected actual pre-collision time is retained literally when the
two interacting molecule slots and their edges are reversed. -/
theorem definition53_exists_timedEdgeInteraction_swap_iff_sameLabels
    {first second : Definition53OneLayerCMolecule N ell}
    (z0 : Definition51FullConfiguration d N)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    (∃ context : Definition57FixedInteractionContext truncated second first z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        secondEdge firstEdge ∧
      Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        secondEdge firstEdge time) ↔
    (∃ context : Definition57FixedInteractionContext truncated first second z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge ∧
      Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        firstEdge secondEdge time) := by
  constructor
  · rintro ⟨context, interaction, precollision⟩
    exact ⟨definition57FixedInteractionContext_swap context,
      (definition53EdgeInteraction_swap_iff_sameLabels
        context secondEdge firstEdge).mpr interaction,
      (definition53EdgePrecollisionAt_swap_iff
        context secondEdge firstEdge time).mpr precollision⟩
  · rintro ⟨context, interaction, precollision⟩
    exact ⟨definition57FixedInteractionContext_swap context,
      (definition53EdgeInteraction_swap_iff_sameLabels
        context firstEdge secondEdge).mpr interaction,
      (definition53EdgePrecollisionAt_swap_iff
        context firstEdge secondEdge time).mpr precollision⟩

end

end Boltzmann.HardSphere
