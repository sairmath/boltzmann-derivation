module

public import Boltzmann.HardSphere.AlexanderBackwardWord
public import Boltzmann.HardSphere.AlexanderExtendedLocalFiniteness

/-!
# Constructing backward words from the actual collision carrier

The exact finite set of collisions strictly before an observation is
peeled at its actual maximum. Every recursive step supplies a real open
event-free gap and a genuine oriented collision, canonically oriented by
the unordered pair's smaller label. No prescribed collision word, inverse
certificate, or surrogate trajectory is an input.

For every actual E-certificate the existing physical BFK proof supplies
global finiteness and a uniform length bound. Thus the final E conclusion
does not add a local-finiteness or exceptional-set premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Canonical orientation chooses exactly one representative of the
actual unordered colliding pair and reverses its normal when necessary. -/
theorem CollisionAt.exists_alexanderBackwardPair
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {t : ℝ≥0}
    (collision : CollisionAt ε γ t) :
    ∃ (p : AlexanderBackwardPair N) (ω : Boltzmann.Velocity d),
      CollisionAtPair ε γ t p.1.1 p.1.2 ω := by
  obtain ⟨i, j, ω, actual⟩ := collision
  rcases lt_or_gt_of_ne actual.precollisional.1 with ordered | reversed
  · exact ⟨⟨(i, j), ordered⟩, ω, actual⟩
  · exact ⟨⟨(j, i), reversed⟩, -ω, actual.swap⟩

/-- Finite actual collision times determine a realized backward word of
EXACTLY that cardinality. Incoming observation events are excluded; a
zero-time collision is included whenever the observation is positive. -/
theorem exists_actualBackwardCollisionWord_of_finite
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} (T : ℝ≥0)
    (finite : (collisionTimes ε γ ∩ Iio T).Finite) :
    ∃ word : List (AlexanderBackwardPair N),
      ActualBackwardCollisionWord ε γ T word ∧ word.length = finite.toFinset.card := by
  classical
  have construct (s : Finset ℝ≥0) : ∀ T : ℝ≥0,
      (∀ t, t ∈ s ↔ CollisionAt ε γ t ∧ t < T) →
      ∃ word : List (AlexanderBackwardPair N),
        ActualBackwardCollisionWord ε γ T word ∧ word.length = s.card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro T carrier
      by_cases nonempty : s.Nonempty
      · let a := s.max' nonempty
        have member : a ∈ s := s.max'_mem nonempty
        have event := (carrier a).mp member
        have smaller : s.erase a ⊂ s := Finset.erase_ssubset member
        have earlierCarrier (t : ℝ≥0) :
            t ∈ s.erase a ↔ CollisionAt ε γ t ∧ t < a := by
          constructor
          · intro ht
            obtain ⟨different, inside⟩ := Finset.mem_erase.mp ht
            exact ⟨((carrier t).mp inside).1,
              lt_of_le_of_ne (s.le_max' t inside) different⟩
          · rintro ⟨actual, before⟩
            exact Finset.mem_erase.mpr ⟨before.ne,
              (carrier t).mpr ⟨actual, before.trans event.2⟩⟩
        obtain ⟨word, actual, length⟩ := ih (s.erase a) smaller a earlierCarrier
        have gap : CollisionFreeInterval ε γ a T := by
          refine ⟨event.2, Set.disjoint_left.mpr ?_⟩
          intro t inside collision
          have memberT := (carrier t).mpr ⟨collision, inside.2⟩
          exact (not_lt_of_ge (s.le_max' t memberT)) inside.1
        obtain ⟨p, ω, collision⟩ := event.1.exists_alexanderBackwardPair
        refine ⟨p :: word, .cons p ω gap collision actual, ?_⟩
        rw [List.length_cons, length]
        exact Finset.card_erase_add_one member
      · have empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
        refine ⟨[], .nil ?_, by simp only [List.length_nil, empty, Finset.card_empty]⟩
        intro t before collision
        have member := (carrier t).mpr ⟨collision, before⟩
        simp only [empty, Finset.notMem_empty] at member
  apply construct finite.toFinset T
  intro t
  exact finite.mem_toFinset

/-- Every actual E-certificate has a genuine backward word uniformly
bounded by the PROVED physical BFK constant. No word or finiteness witness
is supplied by the caller. -/
theorem ExtendedDynamicsCertificate.exists_bounded_actualBackwardCollisionWord
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0) :
    ∃ word : List (AlexanderBackwardPair N),
      ActualBackwardCollisionWord ε certificate.trajectory T word ∧
      (word.length : ℝ) ≤ bFKCollisionBound N ∧
      alexanderBackwardWordInitial ε word ((T : ℝ), certificate.trajectory T) = Z := by
  classical
  have bound := certificate.satisfiesBFKCollisionBound
  have finite := bound.collisionTimesFinite.inter_of_left (Iio T)
  obtain ⟨word, actual, length⟩ := exists_actualBackwardCollisionWord_of_finite T finite
  have subset : finite.toFinset ⊆ bound.collisionTimesFinite.toFinset := by
    intro t inside
    exact bound.collisionTimesFinite.mem_toFinset.mpr (finite.mem_toFinset.mp inside).1
  have count : finite.toFinset.card ≤ (collisionTimes ε certificate.trajectory).ncard := by
    rw [Set.ncard_eq_toFinset_card _ bound.collisionTimesFinite]
    exact Finset.card_le_card subset
  refine ⟨word, actual, ?_, ?_⟩
  · rw [length]
    have castCount : (finite.toFinset.card : ℝ) ≤
        (collisionTimes ε certificate.trajectory).ncard := by
      exact_mod_cast count
    exact castCount.trans bound.collisionCount_le
  · exact (actual.decode_initial certificate.diameter_positive certificate.admissible
      certificate.freeFlightTrajectory).trans certificate.initial

end Boltzmann.HardSphere
