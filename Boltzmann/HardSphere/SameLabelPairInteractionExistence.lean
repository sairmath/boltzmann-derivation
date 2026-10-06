module

public import Boltzmann.HardSphere.SameLabelPairInteractionNaturality
public import Boltzmann.HardSphere.SameLabelPairSwapInteraction

/-!
# Existence of genuine pair-interaction contexts on unchanged physical labels

The existential event keeps every field of the existing fixed interaction
context, including disjoint supports, both reduction witnesses and composed
trajectory admissibility. Forward and inverse full molecule isomorphisms
construct those contexts; neither direction assumes the missing context.

The two statements use the same selected truncated dynamics and initial
configuration. They concern actual image edges and actual slot reversal,
without a rule-equivariance, prescribed-flow or presentation-alignment
premise. They do not yet identify any independently chosen joined-pair
boundary presentation.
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

/-- Existence of a complete genuine interaction context transports in both
directions through same-physical-label isomorphisms at their actual edges. -/
theorem definition53_exists_edgeInteraction_isoMap_iff_sameLabels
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
    (secondEdge : second.data.incidence.Edge) :
    (∃ context : Definition57FixedInteractionContext truncated first' second' z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge)) ↔
    (∃ context : Definition57FixedInteractionContext truncated first second z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge) := by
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
  · rintro ⟨context, interaction⟩
    refine ⟨definition57FixedInteractionContext_isoMap
      iso₁.symm hset₁.symm hinverse₁ iso₂.symm hset₂.symm hinverse₂ z0 context, ?_⟩
    have hmapped := (definition53EdgeInteraction_isoMap_iff_sameLabels
      iso₁.symm hset₁.symm hinverse₁ iso₂.symm hset₂.symm hinverse₂ z0 context
      (iso₁.incidenceIso.edgeEquiv firstEdge)
      (iso₂.incidenceIso.edgeEquiv secondEdge)).mpr interaction
    simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm,
      Equiv.symm_apply_apply] using hmapped
  · rintro ⟨context, interaction⟩
    exact ⟨definition57FixedInteractionContext_isoMap
      iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context,
      (definition53EdgeInteraction_isoMap_iff_sameLabels
        iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context
        firstEdge secondEdge).mpr interaction⟩

/-- Reversing the two actual molecule/edge slots preserves the existential
interaction event; each direction constructs the required swapped context. -/
theorem definition53_exists_edgeInteraction_swap_iff_sameLabels
    {first second : Definition53OneLayerCMolecule N ell}
    (z0 : Definition51FullConfiguration d N)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    (∃ context : Definition57FixedInteractionContext truncated second first z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        secondEdge firstEdge) ↔
    (∃ context : Definition57FixedInteractionContext truncated first second z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge) := by
  constructor
  · rintro ⟨context, interaction⟩
    exact ⟨definition57FixedInteractionContext_swap context,
      (definition53EdgeInteraction_swap_iff_sameLabels
        context secondEdge firstEdge).mpr interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨definition57FixedInteractionContext_swap context,
      (definition53EdgeInteraction_swap_iff_sameLabels
        context firstEdge secondEdge).mpr interaction⟩

end

end Boltzmann.HardSphere
