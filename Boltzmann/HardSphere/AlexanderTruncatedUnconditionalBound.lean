module

public import Boltzmann.HardSphere.AlexanderTruncatedPhysicalBounds

/-!
# Truncated collision bounds without a regular-initial-state premise

At every actual collision the concrete history rule supplies its finite
incoming word. The isolated right neighborhood of that actual event lets us
append it. The resulting exact event equivalence injects any finite set of
earlier collisions into a word already covered by the truncation induction.
An infinite collision set would have finite subsets exceeding this uniform
bound, so finiteness is proved before taking `ncard`.

No BFK collision bound or exceptional-set avoidance is used in this proof.
The hypothesis is an actual physical certificate for the computed history
rule, not existence at every singular initial state. The source C-molecule
comparison and truncated integral theorem remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Every finite subset of actual collision times satisfies the uniform
bound. Its injection into a physical word is constructed explicitly. -/
theorem ModifiedDynamicsCertificate.truncatedFiniteSubset_collisionCount_le
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (s : Finset ℝ≥0) (subset : (s : Set ℝ≥0) ⊆ collisionTimes ε certificate.trajectory) :
    s.card ≤ N - 1 + Γ * N := by
  classical
  by_cases nonempty : s.Nonempty
  · let a := s.max' nonempty
    have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a := subset (s.max'_mem nonempty)
    obtain ⟨i, j, ω, collision⟩ := event
    have enabled := ((certificate.exists_collisionAtPair_iff a collision.precollisional.1).mp
      ⟨ω, collision⟩).2
    change decide (AlexanderTruncatedOrderedHistoryGate Λ Γ (certificate.history a) i j) = true at enabled
    obtain ⟨word, history, _gate⟩ := of_decide_eq_true enabled
    have actual := (alexanderHistoryRealizesWord_iff certificate.admissible a word).mp history
    have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a := ⟨i, j, ω, collision⟩
    obtain ⟨p, η, selected⟩ := event.exists_alexanderBackwardPair
    obtain ⟨b, order, after⟩ := certificate.admissible.exists_collisionFree_right_interval event
    have whole : ActualBackwardCollisionWord ε certificate.trajectory b (p :: word) :=
      .cons p η ⟨order, Set.disjoint_left.mpr (fun t ht hit => after t ⟨ht.1, ht.2.le⟩ hit)⟩
        selected actual
    obtain ⟨events, _physical⟩ := whole.exists_eventEquiv
    let embed : s → AlexanderCollisionWordEdge (p :: word) := fun t =>
      events.symm ⟨t.1, subset t.2, (s.le_max' t.1 t.2).trans_lt order⟩
    have injective : Function.Injective embed := by
      intro t u same
      have equalEvents := events.symm.injective same
      have equalTimes := congrArg Subtype.val equalEvents
      exact Subtype.ext equalTimes
    have size : s.card ≤ (p :: word).length := by
      calc
        s.card = Fintype.card s := (Fintype.card_coe s).symm
        _ ≤ Fintype.card (AlexanderCollisionWordEdge (p :: word)) := Fintype.card_le_of_injective embed injective
        _ = (p :: word).length := card_alexanderCollisionWordEdge _
    exact size.trans ((certificate.truncatedCollisionWord whole).length_le hΛ)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty, Nat.zero_le]

/-- The actual global collision carrier is finite and has the Alexander
bound for every certificate, without an exceptional-set or finiteness premise. -/
theorem ModifiedDynamicsCertificate.truncatedCollisionCount_le_without_exceptionalPremise
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) :
    (collisionTimes ε certificate.trajectory).Finite ∧
      (collisionTimes ε certificate.trajectory).ncard ≤ N - 1 + Γ * N := by
  classical
  have finite : (collisionTimes ε certificate.trajectory).Finite := by
    by_contra infinite
    obtain ⟨s, subset, card⟩ := Set.Infinite.exists_subset_card_eq infinite (N - 1 + Γ * N + 1)
    have bound := certificate.truncatedFiniteSubset_collisionCount_le hΛ s subset
    omega
  refine ⟨finite, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ finite]
  exact certificate.truncatedFiniteSubset_collisionCount_le hΛ finite.toFinset
    (fun _ ht => finite.mem_toFinset.mp ht)

/-- Every incoming observation of every such physical certificate admits
an actual word whose computed components obey both truncation bounds. -/
theorem ModifiedDynamicsCertificate.exists_truncatedWord_with_cluster_bounds
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    ∃ word : List (AlexanderBackwardPair N), ActualBackwardCollisionWord ε certificate.trajectory T word ∧
      AlexanderTruncatedGraphInvariant (alexanderCollisionWordGraph word) Λ Γ ∧
        word.length ≤ N - 1 + Γ * N := by
  have finite := (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1
  obtain ⟨word, actual, _count⟩ := exists_actualBackwardCollisionWord_of_finite T
    (finite.inter_of_left (Iio T))
  exact ⟨word, actual, certificate.truncatedWord_cluster_bounds hΛ actual⟩

end Boltzmann.HardSphere
