module

public import Boltzmann.HardSphere.AlexanderIncomingCollisionGraph
public import Boltzmann.HardSphere.AlexanderTruncatedUnconditionalBound

/-!
# Truncation bounds on actual particle and collision-time components

The physical certificate already contains dimension at least two, positive
diameter, Euclidean admissibility and the exact history-dependent collision
law. From that law we derive global collision finiteness, construct the actual
incoming graph and transport the proved word invariant by its genuine graph
isomorphism. No word, finite-time enumeration or cluster bound is assumed.

The carrier is strict at the observation time, matching the incoming history.
These are actual particle/event components, not yet the source's layered
C-molecule bond components. The particle-count rule remains distinct from the
printed atom-count variant, and no terminal collision is silently discarded
when comparing a different, closed time carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- The actual finite incoming time carrier is derived from the physical rule,
not supplied as a new certificate field or exceptional-state premise. -/
@[reducible]
def ModifiedDynamicsCertificate.truncatedIncomingCollisionTimeFintype
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    Fintype (AlexanderIncomingCollisionTime ε certificate.trajectory T) :=
  ((certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1.inter_of_left
    (Iio T)).fintype

/-- Every actual incoming particle/time component obeys both truncation bounds. -/
theorem ModifiedDynamicsCertificate.truncatedIncomingGraph_cluster_bounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
    AlexanderTruncatedGraphInvariant (alexanderIncomingCollisionGraph ε certificate.trajectory T) Λ Γ := by
  letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
  obtain ⟨word, actual, invariant, _bound⟩ := certificate.exists_truncatedWord_with_cluster_bounds hΛ T
  exact (alexanderTruncatedGraphInvariant_iff_of_iso actual.incomingCollisionGraphIso Λ Γ).mp invariant

/-- The source Euler expression counts real collision times and real particles;
its nonnegativity and recollision bound follow on each physical component. -/
theorem ModifiedDynamicsCertificate.truncatedIncomingGraph_component_counts
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) (p : Fin N) :
    letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
    let graph := alexanderIncomingCollisionGraph ε certificate.trajectory T
    (alexanderClusterParticles graph p).card ≤ Λ ∧
      0 ≤ (alexanderClusterCollisions graph p).card -
        (alexanderClusterParticles graph p).card + (1 : ℤ) ∧
      (alexanderClusterCollisions graph p).card -
        (alexanderClusterParticles graph p).card + (1 : ℤ) ≤ (Γ : ℤ) := by
  letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
  have bounds := certificate.truncatedIncomingGraph_cluster_bounds hΛ T p
  exact ⟨bounds.1, alexanderClusterExcess_nonneg _ p, bounds.2⟩

/-- The whole incoming graph has the sharper Alexander collision bound. -/
theorem ModifiedDynamicsCertificate.truncatedIncomingGraph_collisionCount_le
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
    Fintype.card (AlexanderIncomingCollisionTime ε certificate.trajectory T) ≤ N - 1 + Γ * N := by
  letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
  obtain ⟨word, actual, _invariant, bound⟩ := certificate.exists_truncatedWord_with_cluster_bounds hΛ T
  rw [actual.card_incomingCollisionTime]
  exact bound

/-- The governing Boolean is exactly the two numerical tests on the actual
incoming graph, independent of an enumeration or an orientation of its edges. -/
theorem ModifiedDynamicsCertificate.truncatedIncomingGraph_governing_iff
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) (a b : Fin N) (different : a ≠ b) :
    letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
    alexanderTruncatedHistoryGoverningProperty Λ Γ T (certificate.history T)
        (distinctParticlePair a b different) = true ↔
      AlexanderTruncatedGraphGate (alexanderIncomingCollisionGraph ε certificate.trajectory T) Λ Γ a b := by
  letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
  obtain ⟨word, actual, _invariant, _bound⟩ := certificate.exists_truncatedWord_with_cluster_bounds hΛ T
  exact (alexanderTruncatedHistoryGoverningProperty_eq_true_iff
    certificate.admissible actual a b different).trans
      (alexanderTruncatedGraphGate_iff_of_iso actual.incomingCollisionGraphIso Λ Γ a b)

/-- The next genuine collision satisfies exactly the physical pre-collision
condition and the computed tests on the STRICTLY earlier actual graph. Both
oriented normals remain quantified; contact alone does not count as an event. -/
theorem ModifiedDynamicsCertificate.truncatedIncomingGraph_collision_iff
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) (a b : Fin N) (different : a ≠ b) :
    letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
    (∃ ω : Boltzmann.Velocity d, CollisionAtPair ε certificate.trajectory T a b ω) ↔
      (∃ ω : Boltzmann.Velocity d, PrecollisionalAt ε certificate.trajectory T a b ω) ∧
        AlexanderTruncatedGraphGate (alexanderIncomingCollisionGraph ε certificate.trajectory T) Λ Γ a b := by
  letI := certificate.truncatedIncomingCollisionTimeFintype hΛ T
  rw [certificate.exists_collisionAtPair_iff T different,
    certificate.truncatedIncomingGraph_governing_iff hΛ T a b different]

end Boltzmann.HardSphere
