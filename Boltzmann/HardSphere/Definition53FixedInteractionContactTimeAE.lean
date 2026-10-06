module

public import Boltzmann.HardSphere.Definition53DisjointReductionEdgeVelocityAE
public import Boltzmann.HardSphere.EdgePrecollisionWitnessIndependence
public import Boltzmann.HardSphere.Definition53EdgeContactTimeRigidity

/-!
# Almost-everywhere rigidity for every actual fixed-pair interaction context

Fix the original two C-molecules and the actual truncated dynamics BEFORE
the original physical initial-volume exceptional set. If their particle
sets are disjoint, the proved actual-reduction velocity theorem applies
simultaneously to all context witnesses and all original edge pairs. If
they are not disjoint, no existing fixed interaction context is possible.

The affine contact theorem and exact same-time witness comparison then
give uniqueness even when the two contacts use DIFFERENT actual contexts.
Both original piece carriers and the closed window remain in the contact
predicates. There is no measurable witness selection, assumed relative
velocity inequality, union-flow identification or uncountable intersection
over molecule presentations. This does not identify certified and paper
order factors.

Source: Definitions 5.1(3), 5.3 and 5.7, Remark 5.4 and the Euclidean
two-contact argument in Proposition 10.4(2) of the locked paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (first second : Definition53OneLayerCMolecule N ell)

/-- ONE original physical AE set works for every actual context and every
original edge pair, with the two original molecules fixed before AE. -/
theorem ae_definition57FixedInteractionContexts_all_edge_virtualVelocities_ne
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (context : Definition57FixedInteractionContext truncated first second z0)
        (firstEdge : first.data.incidence.Edge)
        (secondEdge : second.data.incidence.Edge),
        Boltzmann.velocity
            (context.toDefinition53InteractionContext.firstEdgePiece firstEdge).virtualPhase ≠
          Boltzmann.velocity
            (context.toDefinition53InteractionContext.secondEdgePiece secondEdge).virtualPhase := by
  by_cases hdisjoint : Disjoint first.particleSet second.particleSet
  · have good := ae_definition53DisjointReductionWitnesses_all_edge_virtualVelocities_ne
      truncated (definition57DisjointMoleculePair first second hdisjoint) hd hepsilon
    filter_upwards [good] with z0 allWitnesses
    intro context firstEdge secondEdge
    exact allWitnesses context.firstReduction context.secondReduction firstEdge secondEdge
  · exact Filter.Eventually.of_forall fun _ context => False.elim
      (hdisjoint context.particleSets_disjoint)

/-- At almost every original initial point, two genuine contacts on the
same original edge pair have the same time, even with different actual
reduction/context witnesses. No first-contact hypothesis is inserted. -/
theorem ae_definition57FixedInteractionContexts_edgePrecollision_time_unique
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (context context' : Definition57FixedInteractionContext truncated first second z0)
        (firstEdge : first.data.incidence.Edge)
        (secondEdge : second.data.incidence.Edge)
        (firstTime secondTime : ℝ≥0),
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          firstEdge secondEdge firstTime →
        Definition53EdgePrecollisionAt context'.toDefinition53InteractionContext
          firstEdge secondEdge secondTime →
        firstTime = secondTime := by
  have good := ae_definition57FixedInteractionContexts_all_edge_virtualVelocities_ne
    truncated first second (lt_of_lt_of_le (by decide : 0 < 2) hdimension) hepsilon
  filter_upwards [good] with z0 allContexts
  intro context context' firstEdge secondEdge firstTime secondTime firstContact secondContact
  have secondContact' :=
    (definition57FixedInteractionContext_edgePrecollisionAt_iff
      context' context firstEdge secondEdge secondTime).mp secondContact
  exact definition53EdgePrecollisionAt_time_unique_of_virtualVelocities_ne
    hdimension hepsilon context.toDefinition53InteractionContext
    firstEdge secondEdge firstContact secondContact' (allContexts context firstEdge secondEdge)

end

end Boltzmann.HardSphere
