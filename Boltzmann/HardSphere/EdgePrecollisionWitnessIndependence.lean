module

public import Boltzmann.HardSphere.ReductionWitnessComparison

/-!
# Exact edge-contact time sets do not depend on reduction witnesses

For two complete interaction contexts over the SAME molecules, truncated
dynamics and initial configuration, both assigned linear pieces agree.
Consequently the entire set of Definition-5.3 pre-collision times agrees,
not merely the existence of an interaction. The numeric time, closed layer
window, both complete piece carriers and pair-composed trajectory are kept.

This compares witnesses at a fixed time; it does not assert uniqueness of
contact times or independence of an arbitrary choice from their time set.
No strict incoming condition or first-contact condition is inserted.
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
    {first second : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}

/-- The whole first linear piece is independent of both reduction witnesses. -/
theorem definition57FixedInteractionContext_firstEdgePiece_eq
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (edge : first.data.incidence.Edge) :
    context.toDefinition53InteractionContext.firstEdgePiece edge =
      context'.toDefinition53InteractionContext.firstEdgePiece edge :=
  congrArg Subtype.val
    (definition53Reduction_edgePiece_eq first.wellFormed
      context.firstReduction.particleLines context'.firstReduction.particleLines
      edge)

/-- The whole second linear piece is independent of both reduction witnesses. -/
theorem definition57FixedInteractionContext_secondEdgePiece_eq
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (edge : second.data.incidence.Edge) :
    context.toDefinition53InteractionContext.secondEdgePiece edge =
      context'.toDefinition53InteractionContext.secondEdgePiece edge :=
  congrArg Subtype.val
    (definition53Reduction_edgePiece_eq second.wellFormed
      context.secondReduction.particleLines context'.secondReduction.particleLines
      edge)

/-- The original pre-collision predicate agrees at every SAME time. -/
theorem definition57FixedInteractionContext_edgePrecollisionAt_iff
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        firstEdge secondEdge time ↔
      Definition53EdgePrecollisionAt context'.toDefinition53InteractionContext
        firstEdge secondEdge time := by
  have hfirst := definition57FixedInteractionContext_firstEdgePiece_eq
    context context' firstEdge
  have hsecond := definition57FixedInteractionContext_secondEdgePiece_eq
    context context' secondEdge
  constructor
  · rintro ⟨hwindow, hfirstTime, hsecondTime, hcontact⟩
    exact ⟨hwindow, hfirst ▸ hfirstTime, hsecond ▸ hsecondTime, hcontact⟩
  · rintro ⟨hwindow, hfirstTime, hsecondTime, hcontact⟩
    exact ⟨hwindow, hfirst ▸ hfirstTime, hsecond ▸ hsecondTime, hcontact⟩

/-- Equality of the complete pre-collision time sets, without a selector. -/
theorem definition57FixedInteractionContext_edgePrecollisionTimes_eq
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    {time : ℝ≥0 | Definition53EdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge time} =
      {time : ℝ≥0 | Definition53EdgePrecollisionAt
        context'.toDefinition53InteractionContext firstEdge secondEdge time} :=
  Set.ext fun time =>
    definition57FixedInteractionContext_edgePrecollisionAt_iff
      context context' firstEdge secondEdge time

/-- If a contact is first, that separate property is also witness-independent.
This does not turn arbitrary pre-collisions into first contacts. -/
theorem definition57FixedInteractionContext_firstEdgePrecollisionAt_iff
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    Definition53FirstEdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge time ↔
      Definition53FirstEdgePrecollisionAt
        context'.toDefinition53InteractionContext firstEdge secondEdge time := by
  have hprec := definition57FixedInteractionContext_edgePrecollisionAt_iff
    context context' firstEdge secondEdge
  constructor
  · rintro ⟨hcontact, hfirst⟩
    exact ⟨(hprec time).mp hcontact,
      fun earlier hearlier => hfirst earlier ((hprec earlier).mpr hearlier)⟩
  · rintro ⟨hcontact, hfirst⟩
    exact ⟨(hprec time).mpr hcontact,
      fun earlier hearlier => hfirst earlier ((hprec earlier).mp hearlier)⟩

/-- Interaction and contact at the SAME supplied time are jointly invariant.
One context carries both predicates on each side. -/
theorem definition57FixedInteractionContext_timedEdgeInteraction_iff
    (context context' : Definition57FixedInteractionContext
      truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    (Definition53EdgeInteraction context.toDefinition53InteractionContext
        firstEdge secondEdge ∧
      Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
        firstEdge secondEdge time) ↔
    (Definition53EdgeInteraction context'.toDefinition53InteractionContext
        firstEdge secondEdge ∧
      Definition53EdgePrecollisionAt context'.toDefinition53InteractionContext
        firstEdge secondEdge time) :=
  and_congr
    (definition57FixedInteractionContext_edgeInteraction_iff
      context context' firstEdge secondEdge)
    (definition57FixedInteractionContext_edgePrecollisionAt_iff
      context context' firstEdge secondEdge time)

end

end Boltzmann.HardSphere
