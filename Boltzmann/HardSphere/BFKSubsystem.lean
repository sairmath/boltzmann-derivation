module

public import Boltzmann.HardSphere.BFKRawTrajectoryExtraction

/-!
# Literal particle restriction and physical subsystem events

Restriction keeps absolute time and phase values unchanged. It is defined
even for the empty subset. It is not declared globally admissible: a
cross-boundary collision outside the isolated window can leave exactly one
restricted velocity discontinuity. Actual internal collisions, however,
correspond exactly, with both orientations and outgoing limits retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal Topology

/-- Canonical enumeration of the literal finite particle subset. -/
def subsystemLabel {N : ℕ} (S : Finset (Fin N)) : Fin S.card ↪ Fin N :=
  (S.orderEmbOfFin rfl).toEmbedding

/-- Every enumerated physical label belongs to the actual subset. -/
theorem subsystemLabel_mem {N : ℕ} (S : Finset (Fin N)) (i : Fin S.card) :
    subsystemLabel S i ∈ S := S.orderEmbOfFin_mem rfl i

/-- Enumeration covers every physical label in the subset, with no loss. -/
theorem mem_iff_exists_subsystemLabel {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    i ∈ S ↔ ∃ k, subsystemLabel S k = i := by
  change i ∈ S ↔ i ∈ Set.range (S.orderEmbOfFin rfl)
  rw [S.range_orderEmbOfFin rfl]
  rfl

/-- Literal restriction of the entire phase path, without changing its clock. -/
def subsystemTrajectory {d N : ℕ} (S : Finset (Fin N)) (γ : RawTrajectory d N) :
    RawTrajectory d S.card := fun t i => γ t (subsystemLabel S i)

/-- Absence of cross-boundary collisions, only at the specified window times.
Both particles are inside or both are outside. No collision freedom of the
complement is imposed. Endpoint inclusion is determined solely by `W`. -/
def NoCrossBoundaryCollisions {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W : Set ℝ≥0) : Prop :=
  ∀ t ∈ W, ∀ i j ω, CollisionAtPair ε γ t i j ω → (i ∈ S ↔ j ∈ S)

/-- Actual internal collision times in the specified window. -/
def subsystemCollisionTimes {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W : Set ℝ≥0) : Set ℝ≥0 :=
  {t | t ∈ W ∧ ∃ (i j : Fin S.card) (ω : Boltzmann.Velocity d),
    CollisionAtPair ε γ t (subsystemLabel S i) (subsystemLabel S j) ω}

/-- The actual event carrier stores absolute time AND unordered physical
particle pair. It does not quotient events by a cardinality argument. -/
abbrev SubsystemWindowEvent {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W : Set ℝ≥0) :=
  {event : ℝ≥0 × Sym2 (Fin N) // event.1 ∈ W ∧
    ∃ (i j : Fin S.card) (ω : Boltzmann.Velocity d),
      event.2 = s(subsystemLabel S i, subsystemLabel S j) ∧
      CollisionAtPair ε γ event.1 (subsystemLabel S i) (subsystemLabel S j) ω}

/-- Restriction preserves the entire oriented internal collision predicate,
including the incoming phase value and the genuine outgoing right limit. -/
theorem subsystemTrajectory_collisionAtPair_iff {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (admissible : AdmissibleTrajectory ε γ)
    (S : Finset (Fin N)) (t : ℝ≥0) (i j : Fin S.card) (ω : Boltzmann.Velocity d) :
    CollisionAtPair ε (subsystemTrajectory S γ) t i j ω ↔
      CollisionAtPair ε γ t (subsystemLabel S i) (subsystemLabel S j) ω := by
  constructor
  · intro collision
    have distinct : subsystemLabel S i ≠ subsystemLabel S j :=
      fun equal => collision.precollisional.1 ((subsystemLabel S).injective equal)
    obtain ⟨a, b, normal, event⟩ := admissible.collisionLaw
      (show t ∈ velocityDiscontinuityTimes γ from
        ⟨subsystemLabel S i, collision.discontinuities.first⟩)
    refine ⟨⟨distinct, collision.precollisional.2⟩,
      ⟨distinct, collision.discontinuities.first, collision.discontinuities.second, ?_⟩,
      collision.outgoing⟩
    intro k
    have first := (event.discontinuities.only (subsystemLabel S i)).mp
      collision.discontinuities.first
    have second := (event.discontinuities.only (subsystemLabel S j)).mp
      collision.discontinuities.second
    rcases first with first | first <;> rcases second with second | second
    · exact False.elim (distinct (first.trans second.symm))
    · simpa only [first, second] using event.discontinuities.only k
    · simpa only [first, second, or_comm] using event.discontinuities.only k
    · exact False.elim (distinct (first.trans second.symm))
  · intro collision
    refine ⟨⟨fun equal => collision.precollisional.1 (congrArg (subsystemLabel S) equal),
      collision.precollisional.2⟩,
      ⟨fun equal => collision.discontinuities.distinct (congrArg (subsystemLabel S) equal),
        collision.discontinuities.first, collision.discontinuities.second, ?_⟩,
      collision.outgoing⟩
    intro k
    exact (collision.discontinuities.only (subsystemLabel S k)).trans
      (or_congr (subsystemLabel S).injective.eq_iff (subsystemLabel S).injective.eq_iff)

/-- Exact equality of the restricted raw collision carrier in the window. -/
theorem subsystemTrajectory_collisionTimes_inter {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (admissible : AdmissibleTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) :
    collisionTimes ε (subsystemTrajectory S γ) ∩ W =
      subsystemCollisionTimes ε γ S W := by
  ext t
  constructor
  · rintro ⟨⟨i, j, ω, event⟩, inside⟩
    exact ⟨inside, i, j, ω, (subsystemTrajectory_collisionAtPair_iff admissible S t i j ω).mp event⟩
  · rintro ⟨inside, i, j, ω, event⟩
    exact ⟨⟨i, j, ω, (subsystemTrajectory_collisionAtPair_iff admissible S t i j ω).mpr event⟩,
      inside⟩

/-- Event time determines the unordered pair by the actual discontinuity
law, not by a numerical count or a assumed carrier equivalence. -/
theorem SubsystemWindowEvent.time_injective {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {S : Finset (Fin N)} {W : Set ℝ≥0} :
    Function.Injective (fun event : SubsystemWindowEvent ε γ S W => event.1.1) := by
  intro a b equal
  change a.1.1 = b.1.1 at equal
  apply Subtype.ext
  apply Prod.ext equal
  obtain ⟨i, j, ω, pair, event⟩ := a.2.2
  obtain ⟨i', j', ω', pair', event'⟩ := b.2.2
  have translated : CollisionAtPair ε γ a.1.1
      (subsystemLabel S i') (subsystemLabel S j') ω' := by
    rw [equal]
    exact event'
  rw [pair, pair']
  exact Sym2.eq_iff.mpr (event.eq_or_swap translated)

/-- A genuine equivalence between actual unordered events and their time
carrier. Pair uniqueness follows from physical event laws. -/
def subsystemEventTimeEquiv {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (S : Finset (Fin N)) (W : Set ℝ≥0) :
    SubsystemWindowEvent ε γ S W ≃ subsystemCollisionTimes ε γ S W :=
  Equiv.ofBijective (fun event => ⟨event.1.1, event.2.1, by
    obtain ⟨i, j, ω, _pair, collision⟩ := event.2.2
    exact ⟨i, j, ω, collision⟩⟩) ⟨by
      intro a b equal
      exact SubsystemWindowEvent.time_injective (congrArg Subtype.val equal), by
    rintro ⟨t, inside, i, j, ω, collision⟩
    exact ⟨⟨(t, s(subsystemLabel S i, subsystemLabel S j)), inside,
      i, j, ω, rfl, collision⟩, rfl⟩⟩

/-- Subsets with at most one physical particle have no internal event,
independently of window endpoints or collisions outside the subset. -/
theorem subsystemCollisionTimes_eq_empty_of_card_le_one {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (S : Finset (Fin N)) (W : Set ℝ≥0) (small : S.card ≤ 1) :
    subsystemCollisionTimes ε γ S W = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨_inside, i, j, ω, collision⟩
  have equal : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact collision.precollisional.1 (congrArg (subsystemLabel S) equal)

end Boltzmann.HardSphere
