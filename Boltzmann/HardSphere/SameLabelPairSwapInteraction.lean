module

public import Boltzmann.HardSphere.InteractionIndicatorsSwapMolecule
public import Boltzmann.HardSphere.SameLabelPairInteractionNaturality

/-!
# Actual pair-swap interaction without a rule-equivariance premise

Reversing the two molecule slots leaves their physical union subset
unchanged by commutativity of union. The existing swap coordinate map is
the identity on physical labels, and the existing swap trajectory and pair
readers identify the complete composed history and unordered particle pair.
The unchanged governing rule consequently receives equal arguments.

All statements use the EXISTING `definition57FixedInteractionContext_swap`,
the same truncated dynamics, and the same original initial configuration.
They do not assume rule equivariance, oracle naturality, partial-dynamics
covariance, or an independently chosen replacement context.

The public identity-subset rule lemma is reused directly. These statements
concern reversal of actual molecule and edge slots only, not identification
with any separately indexed joined pair or certified overlap order.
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
    (context : Definition57FixedInteractionContext truncated first second z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)

/-- The actual swapped context evaluates the SAME governing rule on the
same physical subset, full composed history, and unordered particle pair.
No full rule-equivariance hypothesis is needed. -/
theorem definition53ComposedGoverningValue_swap_sameLabels (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_swap context).toDefinition53InteractionContext
        secondEdge firstEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge time := by
  let molecules := definition57DisjointMoleculePair first second context.particleSets_disjoint
  let swapped := definition57DisjointMoleculePair second first context.particleSets_disjoint.symm
  have hconj := definition53ComposedUnionTrajectory_swap
    (truncated := truncated) molecules z0
  have hrule := definition51ModifiedEvolutionRule_value_eq_of_identitySubsetLabels
    (rule := rule) molecules.unionParticleSet swapped.unionParticleSet
    (definition53SwapDisjointMoleculePair_unionParticleSet molecules)
    (definition53SwapUnionCastEquiv molecules) (fun label => rfl) time
    (context.toDefinition53InteractionContext.composedHistory time)
    ((definition57FixedInteractionContext_swap context).toDefinition53InteractionContext.composedHistory
      time)
    (fun s index => (hconj s.1 index).symm)
    (molecules.edgeParticlePair firstEdge secondEdge)
  change rule swapped.unionParticleSet time
      ((definition57FixedInteractionContext_swap context).toDefinition53InteractionContext.composedHistory
        time)
      (distinctLabelPairCongr (definition53SwapUnionIndexEquiv molecules)
        (molecules.edgeParticlePair firstEdge secondEdge)) =
    rule molecules.unionParticleSet time
      (context.toDefinition53InteractionContext.composedHistory time)
      (molecules.edgeParticlePair firstEdge secondEdge) at hrule
  rw [show distinctLabelPairCongr (definition53SwapUnionIndexEquiv molecules)
      (molecules.edgeParticlePair firstEdge secondEdge) =
      swapped.edgeParticlePair secondEdge firstEdge from
    definition53SwapUnionIndexEquiv_edgeParticlePair molecules firstEdge secondEdge] at hrule
  rw [definition53ComposedGoverningValue_eq_rule, definition53ComposedGoverningValue_eq_rule]
  exact hrule

/-- The complete truncated-overlap clause is invariant under the actual
pair swap, with no extra equivariance or covariance premise. -/
theorem definition53TruncatedOverlap_swap_iff_sameLabels :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_swap context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53TruncatedOverlap
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_swap_iff context firstEdge secondEdge time)
    (by rw [definition53ComposedGoverningValue_swap_sameLabels
      context firstEdge secondEdge time])

/-- The complete Definition-5.3 noninteraction predicate is invariant
under swapping the actual molecule slots and their selected edges. -/
theorem definition53EdgeNoninteraction_swap_iff_sameLabels :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_swap context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53EdgeNoninteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  or_congr (definition53NoOverlap_swap_iff context firstEdge secondEdge)
    (definition53TruncatedOverlap_swap_iff_sameLabels context firstEdge secondEdge)

/-- The complementary interaction predicate has the same exact swap
symmetry on the unchanged physical dynamics and initial configuration. -/
theorem definition53EdgeInteraction_swap_iff_sameLabels :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_swap context).toDefinition53InteractionContext
        secondEdge firstEdge ↔
      Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  not_congr (definition53EdgeNoninteraction_swap_iff_sameLabels context firstEdge secondEdge)

end

end Boltzmann.HardSphere
