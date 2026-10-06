module

public import Boltzmann.HardSphere.AlexanderIncomingCollisionGraph
public import Boltzmann.Molecule.TopologicalReduction
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# A closed collision window as a strictly incoming later window

A finite actual collision-time set has a first collision strictly after any
given time, if there is one. Observing strictly before that next collision
retains exactly the collisions at or before the original time. If there is
no later collision, any strictly later observation works.

The resulting event equivalence fixes every actual time. A collision exactly
at the original horizon is retained; a possible collision at the later
horizon is excluded. Thus neither endpoint needs to be collision-free.
The intermediate interval law is generic set arithmetic and is proved from
finiteness in the existence theorems, not added to a physical certificate.
No new trajectory or reduction is constructed, and no collision or cluster
bound is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Set
open scoped NNReal

variable {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T S : ℝ≥0}

/-- Global finite actual collisions give a strictly later incoming horizon
whose retained events are exactly the original closed-window collisions.
The chosen horizon may itself be the next actual collision time. -/
theorem alexander_exists_closedIncomingHorizon
    (finite : (collisionTimes ε γ).Finite) (T : ℝ≥0) :
    ∃ S : ℝ≥0, T < S ∧
      ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T) := by
  by_cases later : (collisionTimes ε γ ∩ Ioi T).Nonempty
  · obtain ⟨S, member, minimum⟩ := Set.exists_min_image
      (collisionTimes ε γ ∩ Ioi T) id (finite.inter_of_left (Ioi T)) later
    have after : T < S := member.2
    refine ⟨S, after, ?_⟩
    intro t collision
    constructor
    · intro before
      by_contra outside
      have lower : S ≤ t := minimum t ⟨collision, lt_of_not_ge outside⟩
      exact (not_le_of_gt before) lower
    · exact fun within => within.trans_lt after
  · obtain ⟨S, after⟩ := exists_gt T
    refine ⟨S, after, ?_⟩
    intro t collision
    have within : t ≤ T := by
      by_contra outside
      exact later ⟨t, collision, lt_of_not_ge outside⟩
    exact ⟨fun _ => within, fun before => before.trans_lt after⟩

/-- The interval law is equality of the literal actual time sets, including
the old closed endpoint and excluding the later strict endpoint. -/
theorem alexander_closedIncoming_timeSet_eq
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T)) :
    collisionTimes ε γ ∩ Iic T = collisionTimes ε γ ∩ Iio S := by
  ext t
  constructor
  · rintro ⟨collision, within⟩
    exact ⟨collision, (exactLaw t collision).mpr within⟩
  · rintro ⟨collision, within⟩
    exact ⟨collision, (exactLaw t collision).mp within⟩

/-- The genuine closed/strict event equivalence changes only the proof of
window membership, leaving each physical collision time unchanged. -/
def alexanderClosedIncomingEventEquiv
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T)) :
    CollisionOccurrenceOn ε γ T ≃ AlexanderIncomingCollisionTime ε γ S where
  toFun event := ⟨event.1, event.2.2,
    (exactLaw event.1 event.2.2).mpr event.2.1.2⟩
  invFun event := ⟨event.1, ⟨zero_le, (exactLaw event.1 event.2.1).mp event.2.2⟩,
    event.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every forward event retains its literal time. -/
theorem alexanderClosedIncomingEventEquiv_time
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T))
    (event : CollisionOccurrenceOn ε γ T) :
    (alexanderClosedIncomingEventEquiv exactLaw event).1 = event.time := rfl

/-- Every inverse event retains its literal time, including time zero. -/
theorem alexanderClosedIncomingEventEquiv_symm_time
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T))
    (event : AlexanderIncomingCollisionTime ε γ S) :
    ((alexanderClosedIncomingEventEquiv exactLaw).symm event).time = event.1 := rfl

/-- All oriented physical collision witnesses are unchanged, so the event
map cannot exchange one unordered particle pair for another. -/
theorem alexanderClosedIncomingEventEquiv_collisionAtPair_iff
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < S ↔ t ≤ T))
    (event : CollisionOccurrenceOn ε γ T) (i j : Fin N) (ω : Boltzmann.Velocity d) :
    CollisionAtPair ε γ (alexanderClosedIncomingEventEquiv exactLaw event).1 i j ω ↔
      CollisionAtPair ε γ event.time i j ω := Iff.rfl

/-- Finiteness alone constructs a later horizon, equality of the actual
time sets, and a time-preserving event equivalence; no endpoint-freedom
condition or separately assumed interval law is required. -/
theorem alexander_exists_closedIncomingEventEquiv
    (finite : (collisionTimes ε γ).Finite) (T : ℝ≥0) :
    ∃ S : ℝ≥0, T < S ∧
      collisionTimes ε γ ∩ Iic T = collisionTimes ε γ ∩ Iio S ∧
      ∃ equiv : CollisionOccurrenceOn ε γ T ≃ AlexanderIncomingCollisionTime ε γ S,
        ∀ event : CollisionOccurrenceOn ε γ T, (equiv event).1 = event.time := by
  obtain ⟨S, after, exactLaw⟩ := alexander_exists_closedIncomingHorizon finite T
  exact ⟨S, after, alexander_closedIncoming_timeSet_eq exactLaw,
    alexanderClosedIncomingEventEquiv exactLaw,
    alexanderClosedIncomingEventEquiv_time exactLaw⟩

end Boltzmann.HardSphere
