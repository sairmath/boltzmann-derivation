module

public import Boltzmann.HardSphere.AlexanderExactClusterPhysicalBridge
public import Boltzmann.HardSphere.AlexanderIncomingCollisionBounds
public import Boltzmann.HardSphere.AlexanderClosedReductionGraphIso

/-!
# Source exact-cluster bounds for the concrete physical truncation rule

The proved incoming physical invariant bounds literal particle count and
collision Euler excess. A genuine C-molecule reduction now transfers these
to Definition 5.7's actual particle count and bond-based recollision number.
All carrier equivalences are already proved; no bound is a certificate field.

The first helper compares the same horizon with a strict incoming graph.
The final theorem removes terminal collision freedom: proved physical global
finiteness supplies a later observation whose strictly earlier events are
exactly the original closed events, including a terminal collision.
The genuine reduction remains explicit. This does not construct reductions
for arbitrary incoming histories or identify the printed atom-count gate
with the concrete particle-count rule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

/-- Every exact cluster in a genuinely realized C-molecule satisfies the
particle cap and the source bond recollision cap for the concrete truncated
physical rule, at a collision-free reduction horizon. -/
theorem ModifiedDynamicsCertificate.truncatedExactCluster_bounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (M : LabeledMolecule) (hC : M.data.IsCMolecule) {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε certificate.trajectory τ)
    (terminalFree : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory
      (reductionHorizon M.data τ))
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster ≤ Λ ∧
      0 ≤ definition57ExactClusterRecollisionNumber M cluster ∧
      definition57ExactClusterRecollisionNumber M cluster ≤ (Γ : ℤ) := by
  letI := reduction.incomingCollisionTimeFintype terminalFree
  obtain ⟨line, _owner, particleCount, _collisionCount, excess⟩ :=
    alexanderExactCluster_exists_physical_anchor M hC reduction certificate.admissible
      terminalFree cluster
  have bounds := certificate.truncatedIncomingGraph_component_counts hΛ
    (reductionHorizon M.data τ) (reduction.lineParticle line)
  have sameEnumeration := Subsingleton.elim
    (certificate.truncatedIncomingCollisionTimeFintype hΛ (reductionHorizon M.data τ))
    (reduction.incomingCollisionTimeFintype terminalFree)
  dsimp only at bounds
  rw [sameEnumeration] at bounds
  rw [particleCount, excess]
  exact bounds

/-- The literal closed source cluster obeys both truncation bounds even
when a collision occurs exactly at its reduction horizon. A later strict
observation is constructed from proved global collision finiteness. -/
theorem ModifiedDynamicsCertificate.truncatedExactCluster_closed_bounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (M : LabeledMolecule) (hC : M.data.IsCMolecule) {τ : ℝ≥0}
    (reduction : TopologicalReduction M.data ε certificate.trajectory τ)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster ≤ Λ ∧
      0 ≤ definition57ExactClusterRecollisionNumber M cluster ∧
      definition57ExactClusterRecollisionNumber M cluster ≤ (Γ : ℤ) := by
  obtain ⟨S, _later, exactTimes⟩ := alexander_exists_closedIncomingHorizon
    (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1
    (reductionHorizon M.data τ)
  letI := reduction.closedIncomingCollisionTimeFintype exactTimes
  obtain ⟨line, member⟩ := Finset.card_pos.mp
    (definition57ExactClusterParticleNumber_pos M cluster)
  have owner := (definition57_mem_exactClusterLines_iff M cluster line).mp member
  have counts := reduction.closedIncomingCluster_counts certificate.admissible exactTimes line
  have particleCount : definition57ExactClusterParticleNumber M cluster =
      (alexanderClusterParticles (alexanderIncomingCollisionGraph ε certificate.trajectory S)
        (reduction.lineParticle line)).card := by
    rw [← owner, definition57ExactClusterParticleNumber,
      alexanderExactClusterLines_eq_clusterParticles]
    exact counts.1
  have excess : definition57ExactClusterRecollisionNumber M cluster =
      alexanderClusterExcess (alexanderIncomingCollisionGraph ε certificate.trajectory S)
        (reduction.lineParticle line) := by
    rw [← owner, alexanderExactClusterRecollisionNumber_eq_collision_sub_particle_add_one M hC,
      alexanderExactClusterCAtoms_eq_clusterCollisions, definition57ExactClusterParticleNumber,
      alexanderExactClusterLines_eq_clusterParticles]
    exact reduction.closedIncomingClusterExcess_eq certificate.admissible exactTimes line
  have bounds := certificate.truncatedIncomingGraph_component_counts hΛ S
    (reduction.lineParticle line)
  have sameEnumeration := Subsingleton.elim
    (certificate.truncatedIncomingCollisionTimeFintype hΛ S)
    (reduction.closedIncomingCollisionTimeFintype exactTimes)
  dsimp only at bounds
  rw [sameEnumeration] at bounds
  rw [particleCount, excess]
  exact bounds

end Boltzmann.HardSphere
