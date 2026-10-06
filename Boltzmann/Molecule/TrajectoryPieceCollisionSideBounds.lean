module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Actual collision-side bounds on complete trajectory-piece carriers

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28. A side touch is the existing closure-based approach of an
actual free-flight piece together with its actual particle's collision
participation. No one-sided carrier inequality is built into that predicate.

An incoming/bottom touch forces every carrier time to be at or before the
event: a later member and the incoming germ would make velocity constant
on a neighborhood of a genuine collision discontinuity. The separate
zero-time incoming membership branch is retained.

For an outgoing/top touch, a carrier member at or before the event would
force the event and a whole right neighborhood into the piece. Actual
velocity left continuity on the ORIGINAL closed observation window then
glues with that right constancy, contradicting the participating collision.
Thus every outgoing carrier time is strictly after the event. Only local
admissibility on that same window is used, not global admissibility.

The complete piece carrier is never truncated. Queries need not lie in
the observation window; event membership there comes from its genuine
CollisionOccurrenceOn carrier. Time zero, a terminal event and horizon
zero are included. No maximality, positive event time, supplied jump,
phase alignment, incoming/outgoing equality, molecular realization or
prescribed-trajectory assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece

open Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- Every time of a piece touching an actual collision from below is at
or before that collision, without an admissibility or maximality premise. -/
theorem le_collisionTime_of_touchesCollisionOnSide_bottom
    (piece : TrajectoryLinearPiece gamma horizon)
    (event : CollisionOccurrenceOn epsilon gamma horizon)
    (touch : piece.TouchesCollisionOnSide .bottom event)
    (query : ℝ≥0) (member : query ∈ piece.times) :
    query ≤ event.time := by
  by_contra notBefore
  have after : event.time < query := lt_of_not_ge notBefore
  rcases touch with ⟨approach, participation⟩
  rcases approach with incoming | ⟨atZero, eventMember⟩
  · have earlierNonempty : (piece.times ∩ Iio event.time).Nonempty :=
      Set.Nonempty.of_closure ⟨event.time, incoming⟩
    obtain ⟨earlier, earlierMember, earlierBefore⟩ := earlierNonempty
    have neighborhood : piece.times ∈ 𝓝 event.time :=
      Filter.mem_of_superset (Ioo_mem_nhds earlierBefore after)
        (fun nearby between ↦ piece.ordConnected.out earlierMember member
          ⟨between.1.le, between.2.le⟩)
    exact piece.not_participates_of_times_mem_nhds neighborhood participation
  · have neighborhood : piece.times ∈ 𝓝 event.time := by
      apply Filter.mem_of_superset (Iio_mem_nhds after)
      intro nearby beforeQuery
      change nearby < query at beforeQuery
      have nonnegative : event.time ≤ nearby := by rw [atZero]; exact bot_le
      exact piece.ordConnected.out eventMember member ⟨nonnegative, beforeQuery.le⟩
    exact piece.not_participates_of_times_mem_nhds neighborhood participation

/-- Every time of an outgoing piece is strictly after its actual collision.
The left-continuity input is derived from local admissibility on the exact
closed horizon already containing that collision occurrence. -/
theorem collisionTime_lt_of_touchesCollisionOnSide_top
    (piece : TrajectoryLinearPiece gamma horizon)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    (event : CollisionOccurrenceOn epsilon gamma horizon)
    (touch : piece.TouchesCollisionOnSide .top event)
    (query : ℝ≥0) (member : query ∈ piece.times) :
    event.time < query := by
  by_contra notAfter
  have before : query ≤ event.time := le_of_not_gt notAfter
  obtain ⟨later, laterMember, eventBefore⟩ :=
    TrajectoryLinearPiece.exists_lt_of_approaches_top touch.1
  have eventMember : event.time ∈ piece.times :=
    piece.ordConnected.out member laterMember ⟨before, eventBefore.le⟩
  obtain ⟨_, velocity, _, velocityOn⟩ := piece.freeFlight
  have right : ContinuousWithinAt (trajectoryVelocity gamma piece.particle)
      (Ioi event.time) event.time := by
    apply (continuousWithinAt_const : ContinuousWithinAt
      (fun _ : ℝ≥0 ↦ velocity) (Ioi event.time) event.time).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds eventBefore)]
        with nearby afterEvent beforeLater
      change event.time < nearby at afterEvent
      change nearby < later at beforeLater
      exact velocityOn (piece.ordConnected.out eventMember laterMember
        ⟨afterEvent.le, beforeLater.le⟩)
    · exact velocityOn eventMember
  have left : ContinuousWithinAt (trajectoryVelocity gamma piece.particle)
      (Iic event.time) event.time := by
    apply (admissible.velocityLeftContinuous piece.particle event.time
      event.time_mem_window).mono
    intro nearby beforeEvent
    change nearby ≤ event.time at beforeEvent
    exact ⟨⟨bot_le, beforeEvent.trans event.time_mem_window.2⟩, beforeEvent⟩
  obtain ⟨other, normal, collision⟩ := touch.2
  apply collision.discontinuities.first
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨left, continuousWithinAt_Ioi_iff_Ici.mp right⟩

end

end Boltzmann.Molecule.TrajectoryLinearPiece
