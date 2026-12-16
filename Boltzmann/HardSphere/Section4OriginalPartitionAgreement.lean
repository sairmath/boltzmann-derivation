module

public import Boltzmann.HardSphere.Section4ActualCapAgreement
public import Boltzmann.HardSphere.TruncatedDomain

/-!
# The original equation-(4.5) partition witness gives actual finite E/T agreement

Source: arXiv:2408.07818v3, Definition 4.6, equation (4.5), and
Proposition 4.7, printed pages 35--36. The premise below is the EXISTING
Definition46ClusterPartitionWitness, with its original unordered particle
partition, exact component/particle block map, and original caps. It is
applied to an actually constructed incoming C-reduction of the same
E-certificate, at the original positive horizon/width.

The comparison transports actual component vertex cardinalities and
integer circuit ranks through the literal event/word graph isomorphism.
It then invokes pointwise finite-history uniqueness for the concrete
causal rule. It does not assume the desired E/T identity or substitute
an arbitrary error function for the truncated domain. The old all-history
semantic oracle is not constructed, and no AE statement is specialized
to arbitrary trajectories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (queryPositive : 0 < query)

/-- The SAME physical-particle component in the actual incoming reduction
has exactly the original chronological word's particle count and rank. -/
theorem section4OneLayerIncomingView_component_counts (particle : Fin N) :
    let view : Definition43CMoleculePrefixView N :=
      .positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive)
    let graph := orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs
    view.componentParticleLineNumber (view.componentOfParticle particle) =
        Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ∧
      view.componentRecollisionNumber (view.componentOfParticle particle) =
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank := by
  let view := certificate.section4OneLayerIncomingView regular queryPositive
  let reduction := certificate.section4OneLayerIncomingReduction regular queryPositive
  have labels : Definition43PositiveParticleLabelAgreement view reduction :=
    certificate.strictPastCollisionWordGridReduction_particleLabels regular 1 (by omega)
      ⟨query, queryPositive⟩ (by simp)
  letI := reduction.collisionEventFintype
  let source := @closedCollisionEventGraph d N epsilon
    (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) query
    reduction.collisionEventFintype
  let comparison : @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) query)
      (Fin N) (Fin (regular.strictPastCanonicalCollisionPhysicalWord
        regular.strictPastCollisionWordLineLabeling).length)
      (inferInstance) reduction.collisionEventFintype (inferInstance) (inferInstance)
      source (orderedPhysicalCollisionWordGraph
        (regular.strictPastCanonicalCollisionPhysicalWord regular.strictPastCollisionWordLineLabeling)) :=
    historyFreeContinuationCollisionEventGraphIsoCanonicalWord
      (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
      certificate regular.strictPastCollisionWordLineLabeling regular view reduction
  have fixed : comparison.vertexEquiv = Equiv.refl (Fin N) :=
    historyFreeContinuationCollisionEventGraphIsoCanonicalWord_vertexEquiv
      (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
      certificate regular.strictPastCollisionWordLineLabeling regular view reduction
  have sizes := Fintype.card_congr
    (comparison.componentSubgraphVertexEquiv (source.componentOf particle))
  have ranks := comparison.componentSubgraph_circuitRank_eq (source.componentOf particle)
  rw [comparison.componentEquiv_componentOf] at sizes ranks
  change comparison.vertexEquiv = Equiv.refl (Fin N) at fixed
  rw [fixed] at sizes ranks
  change Fintype.card (source.ComponentVertex (source.componentOf particle)) =
    Fintype.card ((orderedPhysicalCollisionWordGraph
      (regular.strictPastCanonicalCollisionPhysicalWord regular.strictPastCollisionWordLineLabeling)).ComponentVertex
        ((orderedPhysicalCollisionWordGraph
          (regular.strictPastCanonicalCollisionPhysicalWord regular.strictPastCollisionWordLineLabeling)).componentOf
            particle)) at sizes
  change (source.componentSubgraph (source.componentOf particle)).circuitRank =
    ((orderedPhysicalCollisionWordGraph
      (regular.strictPastCanonicalCollisionPhysicalWord regular.strictPastCollisionWordLineLabeling)).componentSubgraph
        ((orderedPhysicalCollisionWordGraph
          (regular.strictPastCanonicalCollisionPhysicalWord regular.strictPastCollisionWordLineLabeling)).componentOf
            particle)).circuitRank at ranks
  rw [regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs
    (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    regular.strictPastCollisionWordLineLabeling] at sizes ranks
  exact ⟨(definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
      view reduction labels particle).trans sizes,
    (definition43Positive_componentRecollisionNumber_eq_eventGraphRank
      view reduction labels particle).trans ranks⟩

/-- The literal existing equation-(4.5) partition witness supplies BOTH
caps on the same actual word. No new domain or label convention is used. -/
theorem section4_actual_word_caps_of_clusterPartition
    (Lambda Gamma : ℕ)
    (partition : Definition46ClusterPartitionWitness Lambda Gamma
      (.positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive))) :
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section4ComponentCaps
      Lambda Gamma := by
  intro particle
  obtain ⟨size, rank⟩ :=
    certificate.section4OneLayerIncomingView_component_counts regular queryPositive particle
  rw [← size, ← rank]
  exact ⟨partition.componentParticleLineNumber_le _, partition.componentRecollisionNumber_le _⟩

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Original partition data at the original positive horizon imply
pointwise E/causal-T coincidence at EVERY incoming time through it.
The dynamics and physical carriers are unchanged, and the only regularity
premises concern the two actual finite histories being compared. -/
theorem section4_causal_eq_of_clusterPartition
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (extended : ExtendedDynamicsCertificate epsilon initial)
    (Lambda Gamma : ℕ)
    (truncated : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (horizon : ℝ≥0) (positive : 0 < horizon)
    (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
    (regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon)
    (partition : Definition46ClusterPartitionWitness Lambda Gamma
      (.positiveLayers (extended.section4OneLayerIncomingView regularE positive)))
    (query : ℝ≥0) (within : query ≤ horizon) :
    extended.trajectory query = truncated.trajectory query :=
  extended.section4_causal_eq_through_final_caps Lambda Gamma truncated horizon regularE regularT
    (extended.section4_actual_word_caps_of_clusterPartition regularE positive
      Lambda Gamma partition) query within

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate
