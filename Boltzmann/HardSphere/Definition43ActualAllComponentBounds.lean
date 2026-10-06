module

public import Boltzmann.HardSphere.Definition43PreEventAllComponentBounds
public import Boltzmann.HardSphere.ClosedCollisionFreeContinuationGraph

/-!
# Bounds on every actual post-event molecule component

Locked source: arXiv:2408.07818v3, Definitions 3.13 and 4.3,
Remark 4.4, Proposition 4.5(5), and Appendix A's proof item (4),
printed pages 25--29, 35 and 187. This is one actual collision step,
conditional on the ORIGINAL gate of a supplied incoming-continuation view.

Every original molecule component contains a genuine physical particle,
including an atom-free isolated line. The owner map is proved surjective
from actual edge ownership, not postulated. Consequently the insertion
bounds over physical vertices apply to EVERY original post-view component.

Both actual positive reductions, both physical-label agreements and the
actual terminal collision are retained. The actual closed graph is compared
with the incoming continuation's closed graph plus the actual terminal edge
by the constructed fixed-particle isomorphism. Local counts and ranks are
transported through actual component maps, never through global totals.

The combined bound uses the particle-line reading, with explicit prior
bounds on every original pre-view component. It neither changes the
printed atom-count reading nor supplies existence of either reduction.
No selected-oracle/pre-gate equality, full trajectory invariant, or complete
Proposition 4.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-- Every component of either original prefix-view branch has an actual
physical owner. Empty particle lines are included by original edge ownership. -/
theorem definition43ComponentOfParticle_surjective {N : ℕ}
    (view : Definition43CMoleculePrefixView N) :
    Function.Surjective view.componentOfParticle := by
  cases view with
  | zeroLayer =>
      intro component
      exact ⟨component, rfl⟩
  | positiveLayers positive =>
      intro component
      refine Quotient.inductionOn component ?_
      intro edge
      refine ⟨positive.particleLabelEquiv (positive.data.incidence.lineOfEdge edge), ?_⟩
      change positive.data.incidence.moleculeComponentOfLine
        positive.wellFormed.lineEndWellFormed
        (positive.particleLabelEquiv.symm
          (positive.particleLabelEquiv (positive.data.incidence.lineOfEdge edge))) = _
      rw [positive.particleLabelEquiv.symm_apply_apply]
      exact (positive.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        positive.wellFormed.linePathWellFormed
        (positive.data.incidence.lineOfEdge edge) edge rfl).symm

/-- The original particle-line gate and the actual pre-component bounds
preserve BOTH bounds on EVERY actual post-event molecule component. The
supplied pre-gate is not identified with an arbitrary selected oracle. -/
theorem definition43Positive_actualTerminal_allComponentBounds_of_freeContinuationGate
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    {preTau postTau terminal : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (preView postView : Definition43PositiveCMoleculePrefixView N)
    (preReduction : PrescribedTopologicalReduction preView.data epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory terminal)) preTau terminal)
    (postReduction : PrescribedTopologicalReduction postView.data epsilon
      certificate.trajectory postTau terminal)
    (preLabels : Definition43PositiveParticleLabelAgreement preView preReduction)
    (postLabels : Definition43PositiveParticleLabelAgreement postView postReduction)
    (collision : CollisionAtPair epsilon certificate.trajectory terminal first second normal)
    (Lambda Gamma : ℕ)
    (prior : ∀ component : (Definition43CMoleculePrefixView.positiveLayers preView).Component,
      (Definition43CMoleculePrefixView.positiveLayers preView).componentParticleLineNumber
          component ≤ Lambda ∧
        (Definition43CMoleculePrefixView.positiveLayers preView).componentRecollisionNumber
          component ≤ (Gamma : ℤ))
    (gate : Definition43OrderedClusterGate .particleLineCount Lambda Gamma
      (.positiveLayers preView) first second) :
    ∀ component : (Definition43CMoleculePrefixView.positiveLayers postView).Component,
      (Definition43CMoleculePrefixView.positiveLayers postView).componentParticleLineNumber
          component ≤ Lambda ∧
        (Definition43CMoleculePrefixView.positiveLayers postView).componentRecollisionNumber
          component ≤ (Gamma : ℤ) := by
  letI := postReduction.collisionEventFintype
  letI := preReduction.collisionEventFintype
  let postGraph := @closedCollisionEventGraph d N epsilon certificate.trajectory terminal
    postReduction.collisionEventFintype
  let preGraph := @closedCollisionEventGraph d N epsilon
    (historyFreeContinuation (restrictTrajectory certificate.trajectory terminal)) terminal
    preReduction.collisionEventFintype
  let comparison := closedCollisionEventGraphIsoInsertFreeContinuation
    certificate.admissible collision postReduction.collisionEventFintype
    preReduction.collisionEventFintype
  have fixed : comparison.vertexEquiv = Equiv.refl (Fin N) :=
    closedCollisionEventGraphIsoInsertFreeContinuation_vertexEquiv
      certificate.admissible collision postReduction.collisionEventFintype
      preReduction.collisionEventFintype
  have insertedSizes := definition43OrderedClusterGate_positive_preEvent_insertEdge_allVertexCards_le
    preView preReduction preLabels Lambda Gamma first second
    (fun particle => (prior
      ((Definition43CMoleculePrefixView.positiveLayers preView).componentOfParticle particle)).1) gate
  have insertedRanks := definition43OrderedClusterGate_positive_preEvent_insertEdge_allRanks_le
    preView preReduction preLabels .particleLineCount Lambda Gamma first second
    (fun particle => (prior
      ((Definition43CMoleculePrefixView.positiveLayers preView).componentOfParticle particle)).2) gate
  intro component
  obtain ⟨particle, rfl⟩ := definition43ComponentOfParticle_surjective
    (.positiveLayers postView) component
  have owner : comparison.componentEquiv (postGraph.componentOf particle) =
      (preGraph.insertEdge first second).componentOf particle := by
    rw [comparison.componentEquiv_componentOf, fixed]
    rfl
  have cards := Fintype.card_congr
    (comparison.componentSubgraphVertexEquiv (postGraph.componentOf particle))
  have ranks := comparison.componentSubgraph_circuitRank_eq (postGraph.componentOf particle)
  rw [owner] at cards ranks
  constructor
  · calc
      (Definition43CMoleculePrefixView.positiveLayers postView).componentParticleLineNumber
          ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle particle) =
          Fintype.card (postGraph.ComponentVertex (postGraph.componentOf particle)) :=
        definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
          postView postReduction postLabels particle
      _ = Fintype.card ((preGraph.insertEdge first second).ComponentVertex
          ((preGraph.insertEdge first second).componentOf particle)) := cards
      _ ≤ Lambda := insertedSizes particle
  · calc
      (Definition43CMoleculePrefixView.positiveLayers postView).componentRecollisionNumber
          ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle particle) =
          (postGraph.componentSubgraph (postGraph.componentOf particle)).circuitRank :=
        definition43Positive_componentRecollisionNumber_eq_eventGraphRank
          postView postReduction postLabels particle
      _ = ((preGraph.insertEdge first second).componentSubgraph
          ((preGraph.insertEdge first second).componentOf particle)).circuitRank := ranks
      _ ≤ (Gamma : ℤ) := insertedRanks particle

end

end Boltzmann.HardSphere
