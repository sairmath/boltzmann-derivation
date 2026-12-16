module

public import Boltzmann.Molecule.TopologicalReduction

/-!
# A piece containing zero cannot be an outgoing collision piece

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28. A literal trajectory linear piece has an order-connected
global nonnegative-time carrier and the actual constant-velocity
free-flight law. A top-side collision touch requires a point in the
closure of its strictly later times, together with an actual participating
particle's CollisionAtPair witness and genuine velocity discontinuity.

If the piece contains zero, the top approach supplies some later member.
Order-connectedness then places every time between zero and that member
inside the piece. Its particle velocity is therefore locally constant at
the event on the ORIGINAL nonnegative-time axis, contradicting the actual
collision discontinuity. This also applies at time zero and at a terminal
horizon: no carrier is truncated and no positive event time is assumed.

Only membership of zero in the given piece is assumed. No maximality,
global or local admissibility, separate jump/sign/phase alignment,
collision-free interval, or strengthened top-approach predicate is added.
The actual CollisionAtPair already supplies the needed jump; no outgoing
limit is replaced by an assumed incoming value. This does not establish
that any independently chosen piece contains zero or is source-initial.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece

open Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

/-- An actual free-flight piece containing zero cannot touch an actual
collision on its top/outgoing side, including a collision at zero. -/
theorem not_touchesCollisionOnSide_top_of_zero_mem
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (zeroMem : (0 : ℝ≥0) ∈ piece.times)
    (event : CollisionOccurrenceOn epsilon gamma horizon) :
    ¬ piece.TouchesCollisionOnSide .top event := by
  rintro ⟨approach, participation⟩
  obtain ⟨other, normal, collision⟩ := participation
  change event.time ∈ closure (piece.times ∩ Ioi event.time) at approach
  have laterNonempty : (piece.times ∩ Ioi event.time).Nonempty :=
    Set.Nonempty.of_closure ⟨event.time, approach⟩
  obtain ⟨later, laterMem, eventBefore⟩ := laterNonempty
  obtain ⟨_, velocity, _, velocityOn⟩ := piece.freeFlight
  apply collision.discontinuities.first
  change ContinuousAt (trajectoryVelocity gamma piece.particle) event.time
  apply (continuousAt_const : ContinuousAt
    (fun _ : ℝ≥0 ↦ velocity) event.time).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds eventBefore] with nearby beforeLater
  change nearby < later at beforeLater
  exact velocityOn (piece.ordConnected.out zeroMem laterMem ⟨bot_le, beforeLater.le⟩)

end

end Boltzmann.Molecule.TrajectoryLinearPiece
