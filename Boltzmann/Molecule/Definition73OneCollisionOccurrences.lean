module

public import Boltzmann.Molecule.Definition73OneCollisionAdmissibility
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Exact collision occurrences of the actual one-collision trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
Proposition 7.5, equation (7.15), printed pages 27--28 and 66--67.
Global admissibility and the constructed singleton velocity-discontinuity
set identify the actual collision-time set. For every closed horizon
containing the event, the original `CollisionOccurrenceOn` carrier is
therefore explicitly equivalent to `Unit`.

The occurrence type stores the event time, not an ordered pair or normal.
Its collision proof uses the actual labels 0 and 1 and the canonical
contact normal. Reversing that ordered witness does not create a second
occurrence; equality of the underlying time gives subtype equality.
Both time zero and an event at the horizon are retained. No event,
admissibility, normal, jump or right-limit premise is added to the actual
positive-diameter, strict-incoming and radius-contact data.

This identifies the genuine collision carrier. It does not assert absence
of geometric overlaps, construct a topological reduction or prescribed
flow, or establish a physical-indicator or measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual collision-time set is the singleton event, using the
constructed global admissibility rather than identifying event notions. -/
theorem collisionTimes_definition73OneCollisionTrajectory
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    collisionTimes epsilon (definition73OneCollisionTrajectory epsilon incoming time) =
      {time} := by
  rw [(admissibleTrajectory_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius).collisionTimes_eq]
  exact velocityDiscontinuityTimes_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius

/-- The constructed collision is an actual occurrence in every closed
horizon containing its time, with its original oriented physical witness. -/
def definition73OneCollisionOccurrence
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (horizon : ℝ≥0) (htime : time ≤ horizon) :
    CollisionOccurrenceOn epsilon
      (definition73OneCollisionTrajectory epsilon incoming time) horizon :=
  ⟨time, ⟨bot_le, htime⟩,
    0, 1, definition73ContactNormal epsilon ((time : ℝ), incoming),
    collisionAtPair_definition73OneCollisionTrajectory
      hepsilon incoming time hstrict hradius⟩

/-- The occurrence's actual time reader is the original event time. -/
theorem definition73OneCollisionOccurrence_time
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (horizon : ℝ≥0) (htime : time ≤ horizon) :
    (definition73OneCollisionOccurrence
      hepsilon incoming time hstrict hradius horizon htime).time = time := rfl

/-- The exact collision-occurrence carrier has one element. Ordered-pair
and normal proofs are not additional event identities in this carrier. -/
def definition73OneCollisionOccurrenceEquivUnit
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
    (horizon : ℝ≥0) (htime : time ≤ horizon) :
    CollisionOccurrenceOn epsilon
      (definition73OneCollisionTrajectory epsilon incoming time) horizon ≃ Unit where
  toFun := fun _ ↦ ()
  invFun := fun _ ↦ definition73OneCollisionOccurrence
    hepsilon incoming time hstrict hradius horizon htime
  left_inv := by
    intro event
    apply Subtype.ext
    change time = event.1
    have hevent : event.1 ∈ collisionTimes epsilon
        (definition73OneCollisionTrajectory epsilon incoming time) := event.2.2
    rw [collisionTimes_definition73OneCollisionTrajectory
      hepsilon incoming time hstrict hradius, Set.mem_singleton_iff] at hevent
    exact hevent.symm
  right_inv := by
    intro value
    cases value
    rfl

end

end Boltzmann.Molecule
